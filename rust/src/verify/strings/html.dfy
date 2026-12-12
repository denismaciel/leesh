function PyEscapeHtml(s: string, quote: bool): string
{
  var text := ReplaceStr(ReplaceStr(ReplaceStr(s, "&", "&amp;"), "<", "&lt;"), ">", "&gt;");
  if quote then ReplaceStr(ReplaceStr(text, "\"", "&quot;"), "'", "&#x27;") else text
}

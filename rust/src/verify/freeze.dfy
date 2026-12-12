function Py'Freeze(value: PyObject): PyObject
  decreases value
{
  match value
    case PyMapping(m, _) => PyMapping(map k | k in m :: Py'Freeze(m[k]), false)
    case PyList(xs) => PyTuple(seq(|xs|, i requires 0 <= i < |xs| => Py'Freeze(xs[i])))
    case PyTuple(xs) => PyTuple(seq(|xs|, i requires 0 <= i < |xs| => Py'Freeze(xs[i])))
    case _ => value
}

(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZRK.KReplay.
Import Constr.Unsafe.

Ltac2 decode_fr (fx : constr -> constr) (ph : (evar * constr) list ref option) (tab : string) (secs : ident list) (s : string) : constr :=
  let ad := Int.add in
  let sg := sgo in
  let si := sgi in
  let ag := Array.get in
  let as_ := Array.set in
  let sb l k t := fx (substnl l k t) in
  let mk k := fx (make k) in
  let bm := Binder.unsafe_make in
  let rl := Binder.Relevant in
  let dummy := make (Rel 1) in
  let t1 := Array.make 128 dummy in
  let t2 := Array.make 128 t1 in
  let t3 := Array.make 128 t2 in
  let tt1 := Array.make 128 dummy in
  let tt2 := Array.make 128 tt1 in
  let n1 := Array.make 128 None in
  let n2 := Array.make 128 n1 in
  let ra := Array.make 128 t1 in
  let rb := Array.make 128 t1 in
  let fl () := kr_fail "KReplay: stack underflow" in
  let rec go (p : int) (st : constr list) : constr :=
    match sg s p with
    | O35   =>
      match st with a1 :: r => go (ad p 2) (sb [a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O36   =>
      match st with a1 :: r => go (ad p 3) (sb [a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O37   =>
      go (ad p 3) (sb [(ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: st)
    | O38   =>
      go (ad p 4) (sb [(ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: st)
    | O39   =>
      match st with a2 :: a1 :: r => go (ad p 2) (sb [a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O43   =>
      match st with a2 :: a1 :: r => go (ad p 3) (sb [a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O44   =>
      match st with a2 :: r => go (ad p 3) (sb [a2; (ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O45   =>
      match st with a2 :: r => go (ad p 4) (sb [a2; (ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O47   =>
      match st with a1 :: r => go (ad p 3) (sb [(ag t1 (si s (ad p 2))); a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O48   =>
      match st with a1 :: r => go (ad p 4) (sb [(ag t1 (si s (ad p 3))); a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O49   =>
      go (ad p 4) (sb [(ag t1 (si s (ad p 3))); (ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: st)
    | O50   =>
      go (ad p 5) (sb [(ag t1 (si s (ad p 4))); (ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: st)
    | O51   =>
      match st with a3 :: a2 :: a1 :: r => go (ad p 2) (sb [a3; a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O52   =>
      match st with a3 :: a2 :: a1 :: r => go (ad p 3) (sb [a3; a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O53   =>
      match st with a3 :: a2 :: r => go (ad p 3) (sb [a3; a2; (ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O54   =>
      match st with a3 :: a2 :: r => go (ad p 4) (sb [a3; a2; (ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O55   =>
      match st with a3 :: a1 :: r => go (ad p 3) (sb [a3; (ag t1 (si s (ad p 2))); a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O56   =>
      match st with a3 :: a1 :: r => go (ad p 4) (sb [a3; (ag t1 (si s (ad p 3))); a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O57   =>
      match st with a3 :: r => go (ad p 4) (sb [a3; (ag t1 (si s (ad p 3))); (ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O58   =>
      match st with a3 :: r => go (ad p 5) (sb [a3; (ag t1 (si s (ad p 4))); (ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O59   =>
      match st with a2 :: a1 :: r => go (ad p 3) (sb [(ag t1 (si s (ad p 2))); a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O60   =>
      match st with a2 :: a1 :: r => go (ad p 4) (sb [(ag t1 (si s (ad p 3))); a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O61   =>
      match st with a2 :: r => go (ad p 4) (sb [(ag t1 (si s (ad p 3))); a2; (ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O62   =>
      match st with a2 :: r => go (ad p 5) (sb [(ag t1 (si s (ad p 4))); a2; (ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O63   =>
      match st with a1 :: r => go (ad p 4) (sb [(ag t1 (si s (ad p 3))); (ag t1 (si s (ad p 2))); a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O64   =>
      match st with a1 :: r => go (ad p 5) (sb [(ag t1 (si s (ad p 4))); (ag t1 (si s (ad p 3))); a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O65   =>
      go (ad p 5) (sb [(ag t1 (si s (ad p 4))); (ag t1 (si s (ad p 3))); (ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: st)
    | O66   =>
      go (ad p 6) (sb [(ag t1 (si s (ad p 5))); (ag t1 (si s (ad p 4))); (ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: st)
    | O67   =>
      match st with a4 :: a3 :: a2 :: a1 :: r => go (ad p 2) (sb [a4; a3; a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O68   =>
      match st with a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 2) (sb [a5; a4; a3; a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O69   =>
      match st with a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 2) (sb [a6; a5; a4; a3; a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O70   =>
      match st with a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 2) (sb [a7; a6; a5; a4; a3; a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O71   =>
      match st with a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 2) (sb [a8; a7; a6; a5; a4; a3; a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O72   =>
      match st with a4 :: a3 :: a2 :: a1 :: r => go (ad p 3) (sb [a4; a3; a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O73   =>
      match st with a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 3) (sb [a5; a4; a3; a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O74   =>
      match st with a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 3) (sb [a6; a5; a4; a3; a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O75   =>
      match st with a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 3) (sb [a7; a6; a5; a4; a3; a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O76   =>
      match st with a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 3) (sb [a8; a7; a6; a5; a4; a3; a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O77   =>
      let (l, r) := popn (Int.sub (si s (ad p 1)) 48) st [] in go (ad p 3) (sb l 0 (ag tt1 (si s (ad p 2))) :: r)
    | O78   =>
      let (l, r) := popn (Int.sub (si s (ad p 1)) 48) st [] in go (ad p 4) (sb l 0 (ag (ag tt2 (si s (ad p 2))) (si s (ad p 3))) :: r)
    | O79   =>
      let k := Int.sub (si s (ad p 1)) 48 in let (l, r) := popn k st [] in match r with f :: r => go (ad p 2) (mk (App f (Array.of_list l)) :: r) | _ => fl () end
    | O80   =>
      go (ad p 2) ((ag t1 (si s (ad p 1))) :: st)
    | O81   =>
      go (ad p 3) ((ag (ag t2 (si s (ad p 1))) (si s (ad p 2))) :: st)
    | O82   =>
      match st with a :: _ => as_ t1 (si s (ad p 1)) a; go (ad p 2) st | _ => fl () end
    | O83   =>
      match st with a :: _ => as_ (ag t2 (si s (ad p 1))) (si s (ad p 2)) a; go (ad p 3) st | _ => fl () end
    | O84   =>
      match st with _ :: r => go (ad p 1) r | _ => fl () end
    | O85   =>
      match st with b :: t :: r => go (ad p 1) (mk (Lambda (bm None rl t) b) :: r) | _ => fl () end
    | O86   =>
      match st with b :: r => go (ad p 2) (mk (Lambda (bm None rl (ag t1 (si s (ad p 1)))) b) :: r) | _ => fl () end
    | O87   =>
      match st with b :: t :: r => go (ad p 2) (mk (Lambda (bm (ag n1 (si s (ad p 1))) rl t) b) :: r) | _ => fl () end
    | O88   =>
      match st with b :: r => go (ad p 3) (mk (Lambda (bm (ag n1 (si s (ad p 1))) rl (ag t1 (si s (ad p 2)))) b) :: r) | _ => fl () end
    | O89   =>
      match st with b :: t :: r => go (ad p 3) (mk (Lambda (bm (ag (ag n2 (si s (ad p 1))) (si s (ad p 2))) rl t) b) :: r) | _ => fl () end
    | O90   =>
      match st with b :: r => go (ad p 4) (mk (Lambda (bm (ag (ag n2 (si s (ad p 1))) (si s (ad p 2))) rl (ag t1 (si s (ad p 3)))) b) :: r) | _ => fl () end
    | O91   =>
      match st with b :: t :: r => go (ad p 1) (mk (Prod (bm None rl t) b) :: r) | _ => fl () end
    | O92   =>
      match st with b :: r => go (ad p 2) (mk (Prod (bm None rl (ag t1 (si s (ad p 1)))) b) :: r) | _ => fl () end
    | O93   =>
      match st with b :: t :: r => go (ad p 2) (mk (Prod (bm (ag n1 (si s (ad p 1))) rl t) b) :: r) | _ => fl () end
    | O94   =>
      match st with b :: r => go (ad p 3) (mk (Prod (bm (ag n1 (si s (ad p 1))) rl (ag t1 (si s (ad p 2)))) b) :: r) | _ => fl () end
    | O95   =>
      match st with b :: t :: r => go (ad p 3) (mk (Prod (bm (ag (ag n2 (si s (ad p 1))) (si s (ad p 2))) rl t) b) :: r) | _ => fl () end
    | O96   =>
      match st with b :: r => go (ad p 4) (mk (Prod (bm (ag (ag n2 (si s (ad p 1))) (si s (ad p 2))) rl (ag t1 (si s (ad p 3)))) b) :: r) | _ => fl () end
    | O97   =>
      match st with b :: t :: v :: r => go (ad p 1) (mk (LetIn (bm None rl t) v b) :: r) | _ => fl () end
    | O98   =>
      match st with b :: t :: v :: r => go (ad p 2) (mk (LetIn (bm (ag n1 (si s (ad p 1))) rl t) v b) :: r) | _ => fl () end
    | O99   =>
      match st with b :: t :: v :: r => go (ad p 3) (mk (LetIn (bm (ag (ag n2 (si s (ad p 1))) (si s (ad p 2))) rl t) v b) :: r) | _ => fl () end
    | O100   =>
      match st with t :: c :: r => go (ad p 1) (mk (Cast c Cast.vm t) :: r) | _ => fl () end
    | O101   =>
      match st with t :: c :: r => go (ad p 1) (mk (Cast c Cast.default t) :: r) | _ => fl () end
    | O102   =>
      go (ad p 2) (mk (Rel (Int.sub (si s (ad p 1)) 47)) :: st)
    | O103   =>
      let (c, _) := kr_global false secs tab (kr_num4 s (ad p 1)) in go (ad p 5) (c :: st)
    | O104   =>
      let n := Int.sub (si s (ad p 2)) 48 in as_ n1 (si s (ad p 1)) (Ident.of_string (String.sub s (ad p 3) n)); go (ad p (ad n 3)) st
    | O105   =>
      let n := Int.sub (si s (ad p 3)) 48 in as_ (ag n2 (si s (ad p 1))) (si s (ad p 2)) (Ident.of_string (String.sub s (ad p 4) n)); go (ad p (ad n 4)) st
    | O106   =>
      match st with f :: _ => as_ tt1 (si s (ad p 2)) (mk (App f (ag ra (si s (ad p 1))))); go (ad p 3) st | _ => fl () end
    | O107   =>
      match st with f :: _ => as_ (ag tt2 (si s (ad p 2))) (si s (ad p 3)) (mk (App f (ag ra (si s (ad p 1))))); go (ad p 4) st | _ => fl () end
    | O108   =>
      match st with f :: _ => as_ tt1 (si s (ad p 2)) (mk (App f (ag rb (si s (ad p 1))))); go (ad p 3) st | _ => fl () end
    | O109   =>
      match st with f :: _ => as_ (ag tt2 (si s (ad p 2))) (si s (ad p 3)) (mk (App f (ag rb (si s (ad p 1))))); go (ad p 4) st | _ => fl () end
    | O110   =>
      let (c, r, q) := kr_case ph n2 s (ad p 1) st in go q (c :: r)
    | O111   =>
      match st with a :: _ => a | _ => fl () end
    | O112   =>
      let p := ad p 1 in
      (match sg s p with
       | O35   =>
         let (l, r) := popn (kr_num2 s (ad p 1)) st [] in go (ad p 5) (sb l 0 (ag (ag tt2 (si s (ad p 3))) (si s (ad p 4))) :: r)
       | O36   =>
         let k := kr_num2 s (ad p 1) in let (l, r) := popn k st [] in match r with f :: r => go (ad p 3) (mk (App f (Array.of_list l)) :: r) | _ => fl () end
       | O37   =>
         as_ t2 (si s (ad p 1)) (Array.make 128 dummy); go (ad p 2) st
       | O38   =>
         as_ tt2 (si s (ad p 1)) (Array.make 128 dummy); go (ad p 2) st
       | O39   =>
         as_ n2 (si s (ad p 1)) (Array.make 128 None); go (ad p 2) st
       | O43   =>
         go (ad p 4) (mk (Rel (kr_num3 s (ad p 1))) :: st)
       | O44   =>
         let n := Int.sub (si s (ad p 1)) 48 in go (ad p (ad n 2)) (mk (Var (kr_ident s (ad p 2) n)) :: st)
       | O45   =>
         go (ad p 2) (kr_sort (si s (ad p 1)) :: st)
       | O47   =>
         let (c, q) := kr_global false secs s (ad p 1) in go q (c :: st)
       | O48   =>
         let (c, q) := kr_global true secs s (ad p 1) in go q (c :: st)
       | O49   =>
         let (c, _) := kr_global true secs tab (kr_num4 s (ad p 1)) in go (ad p 5) (c :: st)
       | O50   =>
         let (c, q) := kr_gsort s (ad p 1) in go q (c :: st)
       | O51   =>
         match st with w :: r => go (ad p 3) (kr_rsort w (kr_num2 s (ad p 1)) :: r) | _ => fl () end
       | O52   =>
         match st with w :: r => go (ad p 1) ((match kind w with Rel _ => w | _ => Constr.type w end) :: r) | _ => fl () end
       | O53   =>
         match st with w :: r => go (ad p 1) ((match kind w with Rel _ => w | _ => Std.eval_red w end) :: r) | _ => fl () end
       | O54   =>
         match st with w :: r => let (c, q) := kr_lsort w s (ad p 1) in go q (c :: r) | _ => fl () end
       | O55   =>
         match st with w :: r => let (c, q) := kr_usort w s (ad p 1) in go q (c :: r) | _ => fl () end
       | O56   =>
         match st with b :: a :: r => kr_ucon false a b; go (ad p 1) r | _ => fl () end
       | O57   =>
         match st with b :: a :: r => kr_ucon true a b; go (ad p 1) r | _ => fl () end
       | O58   =>
         let n := kr_num2 s (ad p 3) in as_ (ag n2 (si s (ad p 1))) (si s (ad p 2)) (Ident.of_string (String.sub s (ad p 5) n)); go (ad p (ad n 5)) st
       | O59   =>
         let k := Int.sub (si s (ad p 1)) 48 in as_ ra (si s (ad p 1)) (kr_holes k true); as_ rb (si s (ad p 1)) (kr_holes k false); go (ad p 2) st
       | O60   =>
         match st with f :: _ => as_ (ag tt2 (si s (ad p 3))) (si s (ad p 4)) (mk (App f (kr_holes (kr_num2 s (ad p 1)) false))); go (ad p 5) st | _ => fl () end
       | O61   =>
         match st with a :: r => as_ tt1 (si s (ad p 1)) a; go (ad p 2) r | _ => fl () end
       | O62   =>
         match st with a :: r => as_ (ag tt2 (si s (ad p 1))) (si s (ad p 2)) a; go (ad p 3) r | _ => fl () end
       | O63   =>
         let (c, r, q) := kr_fix n2 s (ad p 1) st in go q (c :: r)
       | O64   =>
         go (ad p 12) (kr_uint s (ad p 1) :: st)
       | O65   =>
         let (c, q) := kr_str s (ad p 1) in go q (c :: st)
       | O66   =>
         let (c, r, q) := kr_bindx n2 s (ad p 1) st in go q (c :: r)
       | O67   =>
         match st with c :: k :: r => go (ad p 3) (kr_proj k (Int.equal (si s (ad p 1)) 49) (Int.equal (si s (ad p 2)) 49) c :: r) | _ => fl () end
       | O68   =>
         as_ t3 (si s (ad p 1)) (Array.make 128 t1); go (ad p 2) st
       | O69   =>
         as_ (ag t3 (si s (ad p 1))) (si s (ad p 2)) (Array.make 128 dummy); go (ad p 3) st
       | O70   =>
         go (ad p 4) ((ag (ag (ag t3 (si s (ad p 1))) (si s (ad p 2))) (si s (ad p 3))) :: st)
       | O71   =>
         match st with a :: _ => as_ (ag (ag t3 (si s (ad p 1))) (si s (ad p 2))) (si s (ad p 3)) a; go (ad p 4) st | _ => fl () end
       | _ => kr_fail "KReplay: bad extended opcode"
       end)
    | _ => kr_fail "KReplay: bad opcode"
    end in
  go 0 [].

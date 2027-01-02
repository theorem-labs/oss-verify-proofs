(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr.
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay KRzUD KRzRange.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Zd_h_dwalkA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require KRzA2B.
Ltac2 tds_tx (pairs : (constr * constr) list) (pc : constr option) : KRzA2B.KTx.tx :=
  let zb := constr:(Z_to_bv 64) in
  let shb1 := constr:(Z_to_bv 64 Shadow.SHB) in
  let shb2 := constr:(Z_to_bv 64 2147450880) in
  let is_shb a := if Constr.equal a shb1 then true else Constr.equal a shb2 in
  let shd := constr:(Shadow.shad) in
  let dst := constr:(@ZApiD.dstrat) in
  let xb1 := constr:(Z_to_bv 64 Zd_h_dwalkA.XB22) in
  let xb2 := constr:(Z_to_bv 64 6258524) in
  let is_zb_of g a :=
    match Constr.Unsafe.kind a with
    | Constr.Unsafe.App f za =>
        if Int.equal (Array.length za) 2 then
          if Constr.equal (Constr.Unsafe.make (Constr.Unsafe.App f (Array.of_list [Array.get za 0]))) zb then
            match Constr.Unsafe.kind (Array.get za 1) with
            | Constr.Unsafe.App h _ => Constr.equal h g
            | _ => false
            end
          else false
        else false
    | _ => false
    end in
  let s2fix args i2 i3 i6 :=
    let s6 := Array.get args i6 in
    if (if Constr.equal s6 xb1 then true else Constr.equal s6 xb2) then
      if is_zb_of dst (Array.get args i2) then
        match Constr.Unsafe.kind (Array.get args i3) with
        | Constr.Unsafe.App zf3 za3 =>
            if Int.equal (Array.length za3) 2 then
              match Constr.Unsafe.kind (Array.get za3 1) with
              | Constr.Unsafe.App _ pa =>
                  if Int.equal (Array.length pa) 2 then
                    Array.set args i2 (Constr.Unsafe.make (Constr.Unsafe.App zf3 (Array.of_list [Array.get za3 0; Array.get pa 0])))
                  else ()
              | _ => ()
              end
            else ()
        | _ => ()
        end
      else ()
    else () in
  let regs args :=
    let n := Array.length args in
    let rec loop j :=
      if Int.lt j n then
        (if Int.ge j 8 then
           if is_shb (Array.get args j) then
             if is_zb_of shd (Array.get args (Int.sub j 2)) then
               let a := Array.get args j in
               let b := Array.get args (Int.sub j 6) in
               Array.set args (Int.sub j 6) a; Array.set args j b;
               s2fix args (Int.sub j 8) (Int.sub j 7) (Int.sub j 4)
             else ()
           else ()
         else ());
        loop (Int.add j 1)
      else () in
    loop 0 in
  let (zbh, zb64) :=
    match Constr.Unsafe.kind zb with
    | Constr.Unsafe.App f za => (f, Array.get za 0)
    | _ => (zb, zb)
    end in
  let pre h a :=
    match pc with
    | Some w =>
        if Int.equal (Array.length a) 2 then
          if Constr.equal h zbh then
            if Constr.equal (Array.get a 0) zb64 then
              match Constr.Unsafe.kind (Array.get a 1) with
              | Constr.Unsafe.App g _ => if Constr.equal g dst then Some w else None
              | _ => None
              end
            else None
          else None
        else None
    | None => None
    end in
  KRzA2B.KTx.a2b_tx pairs pre regs.
Ltac2 tds_dec (pairs : (constr * constr) list) (pc : constr option) (ph : (evar * constr) list ref option) (tab : string) (secs : string list) (s : string) : constr :=
  KRzA2B.KTx.decode_tx (tds_tx pairs pc) ph tab (KReplay.kr_secs secs) s.
Ltac2 dsw tab secs s :=
  KReplay.kr_revert (); Std.exact_no_check (tds_dec [] None None tab secs s).
Ltac2 dsw_nr tab secs s :=
  Std.exact_no_check (tds_dec [] None None tab secs s).
Ltac2 a2_pairs () := [(constr:(133648%Z), constr:(131072%Z)); (constr:(133648%positive), constr:(131072%positive)); (constr:(133648%N), constr:(131072%N))].
Ltac2 kr_run_a2_A2B tab secs s :=
  KReplay.kr_revert ();
  let ph := { contents := [] } in
  let c := tds_dec (a2_pairs ()) None (Some ph) tab secs s in
  Std.exact_no_check c;
  List.iter (fun (e, b) => Control.new_goal e; Control.enter (fun () => Std.exact_no_check b)) (ph.(contents)).
Ltac2 dswp w tab secs s :=
  KReplay.kr_revert (); Std.exact_no_check (tds_dec [] (Some w) None tab secs s).
Ltac2 dsw_ck tab secs s :=
  Control.refine (fun () => tds_dec [] None None tab secs s).
Ltac2 dsz pc tab secs s :=
  KReplay.kr_revert (); Std.exact_no_check (tds_dec [] pc None tab secs s).

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcC2EntA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcU2EpiA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcU2LoopA1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.



Definition pcz_u2head : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_uncompress2_z + 0x3a4)).
Definition pcz_u2r1 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_uncompress2_z + 0x3b8)).
Definition pcz_u2r2 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_uncompress2_z + 0x3fc)).




Definition pcz_u2exit : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_uncompress2_z + 0x40c)).
Definition pcz_u2ier : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_uncompress2_z + 0x458)).
Definition pcz_infl : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate.
Definition pcz_iend : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateEnd.

 
Definition u2_rcZ (ev lf ao : Z) : Z :=
  if ev =? 2 then 2 ^ 64 - 3
  else if ev =? 1 then 0
  else if ev =? 2 ^ 64 - 5 then (if (lf + ao) mod 2 ^ 64 =? 0 then ev else 2 ^ 64 - 3)
  else ev.

Local Tactic Notation "regs_out" ident(H) int_or_var(k) :=
  do k (split; [lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr _ ?r = _ =>
                   let A := fresh "A" in symex_reg H (r : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw_u
                         | f_equal; repeat match goal with
                                           | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
                                           | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
                                           end; lia
                         | match goal with |- ?G => idtac "REG-U2LOOP" r G end; fail ]
                 end|]).
Local Ltac keep_out H := first [exact H | intros q Hq; apply H; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition u2I_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [pcz_infl] [].
Definition u2H_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcU2LoopA1.pcz_u2out; pcz_u2head] [].
Definition u2X_C2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [pcz_u2exit] [].
Definition u2E_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [pcz_iend] [].
Definition u2R_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcU2EpiA.pcz_u2rel] [].

 
Lemma u2_rout_in : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (S lf ln : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw lf -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcU2LoopA1.U2MAXZ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ln -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= lf < 2 ^ 31 -> 0 <= ln < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 8) 4 0 ->
  (forall x : word, S <= bv_unsigned x < S + 40 -> M x <> None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 40 ->
  exists R' M', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcU2LoopA1.pcz_u2out) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_infl) M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_u2r2 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11; 21; 27]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 32) 4 lf /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 8) 4 ln
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(S + 8, 4); (S + 32, 4)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S lf ln H27 H26 H18 H23 HS HS2 HS8 Hlf Hln CI WS Rs.
  unfold pcz_u2out, pcz_infl, U2MAXZ in *. symex_pc_lit.
  symexF s6a_segs u2I_C 20%nat [true; false; true] [RVal (ELit 0)]
    [(21, EVar 32%nat); (22, ELit 4294967295); (27, EVar 33%nat); (23, EVar 34%nat)]
    [(32%nat, 2 ^ 31); (33%nat, 2 ^ 31); (34%nat, 2 ^ 47)]
    NoRegions [lf; ln; S] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_uncompress2_z + 0x3c0))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2ROUTIN" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 5. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

 
Lemma u2_rout_s1 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (S lf ai : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw lf -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcU2LoopA1.U2MAXZ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= lf < 2 ^ 31 -> 0 < ai < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 8) 4 ai ->
  (forall x : word, S <= bv_unsigned x < S + 40 -> M x <> None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 40 ->
  exists R' M', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcU2LoopA1.pcz_u2out) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_infl) M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_u2r1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11; 21]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 32) 4 lf
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(S + 32, 4)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S lf ai H27 H26 H23 HS HS2 HS8 Hlf Hai CI WS Rs.
  unfold pcz_u2out, pcz_infl, U2MAXZ in *. symex_pc_lit.
  symexF s6a_segs u2I_C 20%nat [true; true] [RVal (EVar 34%nat)]
    [(21, EVar 32%nat); (22, ELit 4294967295); (23, EVar 33%nat)]
    [(32%nat, 2 ^ 31); (33%nat, 2 ^ 47); (34%nat, 2 ^ 31)]
    NoRegions [lf; S; ai] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_uncompress2_z + 0x3c0))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2ROUTS1" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

 
Lemma u2_head_in : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (S ln : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcU2LoopA1.U2MAXZ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ln -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= ln < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 8) 4 0 ->
  (forall x : word, S <= bv_unsigned x < S + 40 -> M x <> None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 40 ->
  exists R' M', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_u2head) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_infl) M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_u2r2 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11; 27]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 8) 4 ln
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(S + 8, 4)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S ln H26 H18 H23 HS HS2 HS8 Hln CI WS Rs.
  unfold pcz_u2head, pcz_infl, U2MAXZ in *. symex_pc_lit.
  symexF s6a_segs u2I_C 20%nat [true; true] [RVal (ELit 0)]
    [(22, ELit 4294967295); (27, EVar 32%nat); (23, EVar 33%nat)]
    [(32%nat, 2 ^ 31); (33%nat, 2 ^ 47)]
    NoRegions [ln; S] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_uncompress2_z + 0x3a4))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2HEADIN" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

 
Lemma u2_head_s1 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (S ai : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 < ai < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 8) 4 ai -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 40 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_u2head) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_infl) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_u2r1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R S ai H23 HS HS2 HS8 Hai CI Rs.
  unfold pcz_u2head, pcz_infl in *. symex_pc_lit.
  symexF s6a_segs u2I_C 12%nat [false] [RVal (EVar 33%nat)]
    [(23, EVar 32%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 31)]
    NoRegions [S; ai] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_uncompress2_z + 0x3a4))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2HEADS1" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  regs_out HR 3. keep_out Hfr.
Qed.

 
Lemma u2_ret_ok : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (S ao : Z) (site : Z),
  (site = pcz_u2r1 \/ site = pcz_u2r2) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= ao < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 32) 4 ao -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 40 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw site) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (if ao =? 0 then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcU2LoopA1.pcz_u2out else pcz_u2head)) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R S ao site Hsite H10 H23 HS HS2 HS8 Hao CO Rs.
  destruct (Z.eqb_spec ao 0) as [-> | Hnz]; destruct Hsite as [-> | ->].
  - unfold pcz_u2r1, pcz_u2out. symex_pc_lit.
    symexF s6a_segs u2H_C 8%nat [true; false] [RVal (ELit 0)]
      [(10, ELit 0); (23, EVar 32%nat)] [(32%nat, 2 ^ 47)]
      NoRegions [S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_uncompress2_z + 0x3b8))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RET1" G end.
    exists R'. split; [symex_pc_lit; exact Hms| keep_out Hfr].
  - unfold pcz_u2r2, pcz_u2out. symex_pc_lit.
    symexF s6a_segs u2H_C 8%nat [false; false] [RVal (ELit 0)]
      [(10, ELit 0); (23, EVar 32%nat)] [(32%nat, 2 ^ 47)]
      NoRegions [S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_uncompress2_z + 0x3fc))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RET2" G end.
    exists R'. split; [symex_pc_lit; exact Hms| keep_out Hfr].
  - unfold pcz_u2r1, pcz_u2head. symex_pc_lit.
    symexF s6a_segs u2H_C 8%nat [true; true] [RVal (EVar 33%nat)]
      [(10, ELit 0); (23, EVar 32%nat)] [(32%nat, 2 ^ 47); (33%nat, 2 ^ 31)]
      NoRegions [S; ao] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_uncompress2_z + 0x3b8))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RET3" G end.
    exists R'. split; [symex_pc_lit; exact Hms| keep_out Hfr].
  - unfold pcz_u2r2, pcz_u2head. symex_pc_lit.
    symexF s6a_segs u2H_C 8%nat [false; true] [RVal (EVar 33%nat)]
      [(10, ELit 0); (23, EVar 32%nat)] [(32%nat, 2 ^ 47); (33%nat, 2 ^ 31)]
      NoRegions [S; ao] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_uncompress2_z + 0x3fc))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RET4" G end.
    exists R'. split; [symex_pc_lit; exact Hms| keep_out Hfr].
Qed.

 
Lemma u2_ret_err : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (e : Z) (site : Z),
  (site = pcz_u2r1 \/ site = pcz_u2r2) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw e -> 0 <= e < 2 ^ 64 -> e <> 0 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw site) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_u2exit) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R e site Hsite H10 He Hnz.
  destruct Hsite as [-> | ->].
  - unfold pcz_u2r1, pcz_u2exit. symex_pc_lit.
    symexF s6a_segs u2X_C2 4%nat [false] (@nil (option expr))
      [(10, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [e] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_uncompress2_z + 0x3b8))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite bv_eqb_lit0_ne; lia).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2ERR1" G end.
    exists R'. split; [symex_pc_lit; exact Hms|]. intros q. apply Hfr. reflexivity.
  - unfold pcz_u2r2, pcz_u2exit. symex_pc_lit.
    symexF s6a_segs u2X_C2 4%nat [true] (@nil (option expr))
      [(10, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [e] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAUS.f_uncompress2_z + 0x3fc))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite bv_eqb_lit0_ne; lia).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2ERR2" G end.
    exists R'. split; [symex_pc_lit; exact Hms|]. intros q. apply Hfr. reflexivity.
Qed.
End FXG.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdInitCellU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdInitRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).



Lemma r30_runs_size : forall x y, Z.of_nat (cells_size [CB 2804 x; CB 2880 y]) = 5684.
Proof. intros x y. reflexivity. Qed.

Lemma r30_cut3 : forall segs m A pre x y post n,
  Z.of_nat (cells_size pre) = n ->
  rw_cells segs m A (pre ++ CB 2804 x :: CB 2880 y :: post) ->
  rw_cells segs m A pre /\ rw_cells segs m (A + n) [CB 2804 x; CB 2880 y] /\ rw_cells segs m (A + n + 5684) post.
Proof.
  intros segs m A pre x y post n E H.
  apply (proj1 (Startup_kit.rw_cells_app segs m A pre _)) in H. destruct H as [H1 H]. rewrite E in H.
  change (CB 2804 x :: CB 2880 y :: post) with ([CB 2804 x; CB 2880 y] ++ post) in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n) _ post)) in H. destruct H as [H2 H3].
  rewrite r30_runs_size in H3.
  split; [exact H1|]. split; [exact H2| exact H3].
Qed.

Lemma r30_join3 : forall segs m A pre x y post n,
  rw_cells segs m A pre -> rw_cells segs m (A + n) [CB 2804 x; CB 2880 y] -> rw_cells segs m (A + n + 5684) post ->
  Z.of_nat (cells_size pre) = n ->
  rw_cells segs m A (pre ++ CB 2804 x :: CB 2880 y :: post).
Proof.
  intros segs m A pre x y post n H1 H2 H3 E.
  apply (proj2 (Startup_kit.rw_cells_app segs m A pre _)). split; [exact H1|]. rewrite E.
  change (CB 2804 x :: CB 2880 y :: post) with ([CB 2804 x; CB 2880 y] ++ post).
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n) _ post)). split; [exact H2|].
  rewrite r30_runs_size. exact H3.
Qed.

Local Ltac r30_pre l :=
  lazymatch l with
  | CB 2804 _ :: _ => constr:(@nil cell)
  | ?c :: ?t => let p := r30_pre t in constr:(c :: p)
  end.
Local Ltac r30_rest l :=
  lazymatch l with
  | CB 2804 ?x :: CB 2880 ?y :: ?t => constr:((x, y, t))
  | _ :: ?t => r30_rest t
  end.
Local Ltac r30_cut H :=
  lazymatch type of H with rw_cells ?sg ?mm ?A ?l =>
    let pre := r30_pre l in
    let r := r30_rest l in
    lazymatch r with (?x, ?y, ?post) =>
      let n := eval vm_compute in (Z.of_nat (cells_size pre)) in
      let k := eval vm_compute in (n + 5684) in
      let HL := fresh "R30L" in let HM := fresh "R30M" in let HH := fresh "R30H" in
      let MU := fresh "R30MU" in let WM := fresh "R30WM" in
      change l with (pre ++ CB 2804 x :: CB 2880 y :: post) in H;
      destruct (r30_cut3 sg mm A pre x y post n ltac:(vm_compute; reflexivity) H) as (HL & HM & HH);
      clear H;
      replace (A + n + 5684) with (A + k) in HH by lia;
      change (rw_cells sg mm (A + n) [CB 2804 x; CB 2880 y]) with (id (rw_cells sg mm (A + n) [CB 2804 x; CB 2880 y])) in HM;
      pose proof (munch_refl [(0, A + n); (A + k, 2^64)] mm) as MU;
      pose proof (wmono_refl sg mm) as WM
    end
  end.


Local Ltac r30_join H :=
  lazymatch goal with HM : id (rw_cells ?sg ?m0 (?A + ?n) [CB 2804 ?x; CB 2880 ?y]) |- _ =>
    let k := eval vm_compute in (n + 5684) in
    lazymatch goal with MU : munch [(0, A + n); (A + k, 2^64)] m0 ?mN |- _ =>
    lazymatch goal with WM : wmono sg m0 mN |- _ =>
    lazymatch goal with HL : rw_cells sg mN A _ |- _ =>
    lazymatch goal with HH : rw_cells sg mN (A + k) _ |- _ =>
      unfold id in HM;
      let M1 := fresh "R30M1" in
      pose proof (rw_cells_transport sg _ m0 mN (A + n) _ HM MU WM
                    ltac:(rewrite r30_runs_size; cbn [disjoint_from]; lia)) as M1;
      replace (A + k) with (A + n + 5684) in HH by lia;
      pose proof (r30_join3 sg mN A _ _ _ _ n HL M1 HH ltac:(vm_compute; reflexivity)) as H;
      cbn [app] in H;
      clear HL HM HH M1 MU
    end end end end
  end.

Section Hz.
Variables (za zf : Z) (j0 j1 : list byte).

 
Definition zs_msg0_hz : list cell :=
  [CB 48 (firstn 48 j0); C8 (Z_to_bv 64 0); CB 8 (skipn 56 j0);
   C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 0); CB 24 j1].

 
Definition zs_st_hz (S : Z) : list cell :=
  [CB 48 (firstn 48 j0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 S);
   C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 0); CB 24 j1].

 
Definition zs_fail_hz (S : Z) : list cell :=
  [CB 48 (firstn 48 j0); C8 (Z_to_bv 64 AddrUS.d_lit_zerr_insufficient_memory); C8 (Z_to_bv 64 S);
   C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 0); CB 24 j1].

Lemma init2_seg0b_hz : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 : word)
    (pv lv w ml st0 wr f : Z),
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 ->
  rw_cells psegsUS m pv zs_msg0_hz ->
  0 <= lv <= 9 -> 8 <= w <= 15 -> 1 <= ml <= 9 -> 0 <= st0 <= 4 -> (f = 0 \/ f = 1) -> (w = 8 -> f = 0) ->
  (forall (t1' a3' a7' : word),
     evt psegsUS Q
       (MS (mkR ra sp gp tp (Z_to_bv 64 pv) t1' t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 5968)
                a3' (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 za) a7'
                (Z_to_bv 64 5968) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 (if w =? 8 then 9 else w))
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x168))) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q
    (MS (mkR ra sp gp tp (Z_to_bv 64 pv) t1 t2 s0 s1 a0 (Z_to_bv 64 lv) (Z_to_bv 64 8) (Z_to_bv 64 w) (Z_to_bv 64 ml)
             (Z_to_bv 64 st0) (Z_to_bv 64 za) (Z_to_bv 64 f) s2 s3 s4 (Z_to_bv 64 wr) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0xfc))) fc None m (seg_rom psegsUS)).


Proof.
  intros until f. intros PV0 PVH PV8 ZH LR WR MR SR FR F8 K. unfold zs_msg0_hz in ZH.
   
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
   
  zstep. rewrite swrap_id32 by lia. zstep. zstep. br_f B2. try clear B2.
   
  zstep. rewrite swrap_id32 by lia. zstep. zstep. br_f B3. try clear B3.
   
  zstep. zstep. zstep.
  destruct (Z.eq_dec w 8) as [W8|W8].
  - subst w. rewrite (F8 eq_refl). rewrite ?Z.land_0_r. zstep. br_f B4. try clear B4.
     
    zstep. zstep. zstep. zstep. zstep. br_f B5. try clear B5. zstep.
     
    do 7 zstep. apply K.
  - replace (Z.b2z (w + -8 <? 1)) with 0 by (destruct (Z.ltb_spec (w + -8) 1); [lia|reflexivity]).
    rewrite Z.land_0_l. zstep. br_f B4. try clear B4.
    zstep. zstep. zstep. zstep. zstep. br_t B5. try clear B5.
    do 7 zstep. rewrite (proj2 (Z.eqb_neq w 8) W8) in K. apply K.
Qed.

 
 




Lemma init2_seg1b_hz : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (j : list byte) (lo pv S lv wr ml wb9 st0 : Z),
  mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsUS m (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegsUS m pv zs_msg0_hz -> rw_cells psegsUS m S (di_pieces zb14) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegsUS m1 (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegsUS m1 pv (zs_st_hz S) -> rw_cells psegsUS m1 S (di_s1 zb14 pv wr wb9 ml) ->
     munch [(pv + 56, pv + 64); (S, S + 5968)] m m1 -> wmono psegsUS m m1 ->
     evt psegsUS Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp (Z_to_bv 64 (Z.shiftl 1 wb9 + -1)) t1 t2
                (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 wb9)) (Z_to_bv 64 2) a3 a4 (Z_to_bv 64 42)
                (Z_to_bv 64 za) (Z_to_bv 64 (Z.land (ml + 9) 255 * 171))
                (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x208))) fc None m1 (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 S) a1 a2 a3 a4 a5 a6 a7
           (Z_to_bv 64 5968) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x188))) fc None m (seg_rom psegsUS)).
Proof.
  intros until st0. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_msg0_hz in ZS. unfold di_pieces in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  r30_cut DS.    
   
  zstep. zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
   
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  zstep.
  r30_join DS.
  rewrite (sllw_1 wb9), (sllw_128 ml), (hshift_val ml) in * by lia.
  apply K; assumption.
Qed.


End Hz.

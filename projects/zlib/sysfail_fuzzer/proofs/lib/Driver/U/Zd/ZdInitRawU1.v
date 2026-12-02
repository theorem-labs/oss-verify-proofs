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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdInitRawU0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.    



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

 



 
Definition zs_st (S : Z) : list cell :=
  [CB 48 (firstn 48 (repeat (Z_to_bv 8 0) 64)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 S);
   C8 (Z_to_bv 64 AddrUS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrUS.f_fa_zfree_hook); C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].



Definition di_x (b : list byte) (pv st wr wb9 ml : Z) (cPB cPBS cMT cWN cPR cHD cLV cSG cSB cLB cSE cHW : cell)
    : list cell :=
  [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st); CB 4 (sl b 12 4); cPB; cPBS; CB 16 (sl b 32 16);
   C4 (Z_to_bv 64 wr); CB 4 (sl b 52 4); CB 8 (sl b 56 8)  ;
   CB 8 (sl b 64 8); cMT; CB 7 (sl b 73 7);
   C4 (Z_to_bv 64 (Z.shiftl 1 wb9)); C4 (Z_to_bv 64 wb9); C4 (Z_to_bv 64 (Z.shiftl 1 wb9 + -1)); CB 4 (sl b 92 4);
   cWN; CB 8 (sl b 104 8); cPR; cHD; CB 4 (sl b 128 4);
   C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 7))); C4 (Z_to_bv 64 (ml + 7)); C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 7) + -1));
   C4 (Z_to_bv 64 ((ml + 9) / 3)); CB 48 (sl b 148 48); cLV; cSG;
   CB 2804 (sl b 204 2804); CB 2880 (sl b 3008 2880); cSB;
   cLB; CB 4 (sl b 5900 4); cSE; CB 44 (sl b 5908 44); cHW; CB 8 (sl b 5960 8)].



 
Definition di_s1 (b : list byte) (pv wr wb9 ml : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (CB 8 (sl b 96 8)) (CB 8 (sl b 112 8))
    (CB 8 (sl b 120 8)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (CB 4 (sl b 5896 4))
    (CB 4 (sl b 5904 4)) (CB 8 (sl b 5952 8)).

 
Lemma sllw_1 : forall w, 9 <= w <= 15 -> bv_swrap 32 (1 ≪ (w mod 32)) = Z.shiftl 1 w.
Proof.
  intros w Hw. assert (C : w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15) by lia.
  destruct C as [->|[->|[->|[->|[->|[->| ->]]]]]]; reflexivity.
Qed.

Lemma sllw_128 : forall ml, 1 <= ml <= 9 -> bv_swrap 32 (128 ≪ (ml mod 32)) = Z.shiftl 1 (ml + 7).
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma hshift_val : forall ml, 1 <= ml <= 9 -> ((Z.land (ml + 9) 255 * 171) mod 18446744073709551616) ≫ 9 = (ml + 9) / 3.
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

 
Lemma init2_seg1_null : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (j : list byte) (lo : Z),
  stk psegsUS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsUS m (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  evt psegsUS (fun ms' => ms' = MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 (-4)) a1 a2 a3 a4 a5 a6 a7
                                        fs2 fs3 fs4 fs5 fs6 fs7 s8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc fra) fc None m (seg_rom psegsUS) /\ stk psegsUS m lo (bv_unsigned sp))
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x16c))) fc None m (seg_rom psegsUS)).


Proof.
  intros until lo. intros ST LOSP FR.
   
  zstep. zstep. zstep. bto B0.
  exact (init2_ret m F fc fra sp gp tp t0 t1 t2 fs0 fs1 _ a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 _ s2 s3 s4 s5 s6 s7 j lo ST LOSP FR).
Qed.




 
Definition zb14 : list byte := repeat (Z_to_bv 8 0) (Z.to_nat 5968).

 
Lemma init2_seg1a : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (pv S : Z),
  0 < S -> S + 2^13 <= 2^64 ->
  evt psegsUS Q
    (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x188))) sp gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S)
             (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 5968) a3 a4 a5 a6 a7
             (Z_to_bv 64 5968) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_memset) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 S) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 5968) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x16c))) fc None m (seg_rom psegsUS)).
Proof.
  intros until S. intros S0 SH K.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. zstep. zstep.
  exact K.
Qed.



Lemma init2_seg1b : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (j : list byte) (lo pv S lv wr ml wb9 st0 : Z),
  mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsUS m (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegsUS m pv zs_msg0 -> rw_cells psegsUS m S (di_pieces zb14) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegsUS m1 (bv_unsigned sp + -80) (di_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegsUS m1 pv (zs_st S) -> rw_cells psegsUS m1 S (di_s1 zb14 pv wr wb9 ml) ->
     munch [(pv + 56, pv + 64); (S, S + 5968)] m m1 -> wmono psegsUS m m1 ->
     evt psegsUS Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp (Z_to_bv 64 (Z.shiftl 1 wb9 + -1)) t1 t2
                (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 wb9)) (Z_to_bv 64 2) a3 a4 (Z_to_bv 64 42)
                (Z_to_bv 64 AddrUS.f_fa_zalloc_hook) (Z_to_bv 64 (Z.land (ml + 9) 255 * 171))
                (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x208))) fc None m1 (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 S) a1 a2 a3 a4 a5 a6 a7
           (Z_to_bv 64 5968) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 wb9) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x188))) fc None m (seg_rom psegsUS)).
Proof.
  intros until st0. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_msg0 in ZS. unfold di_pieces in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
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

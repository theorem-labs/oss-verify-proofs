(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdInitCellP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdInitRawU.    
Import ZdInitRawU(swrap_id32, negw_small, di_ok_facts, sllw_1, sllw_128, hshift_val, sllw_64,
  sx32_small, shl1_range, zx32_lbs, pbs_val, lbs_range, symend_val).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdInitRawP.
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

#[local] Abbreviation mem := (word -> option byte).

 




Lemma init2_seg2 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W : Z) (fs8 : word) (body : list byte),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegsS m pv (zs_st S) -> rw_cells psegsS m S (di_s1 body pv wr wb9 ml) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegsS m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegsS m1 pv (zs_st S) -> rw_cells psegsS m1 S (di_s2 body pv wr wb9 ml W) ->
     munch [(S, S + 5968)] m m1 -> wmono psegsS m m1 ->
     evt psegsS Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 wb9)) (Z_to_bv 64 2) (Z_to_bv 64 0) (Z_to_bv 64 AddrPS.f_fa_zalloc_hook) a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x218))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 W)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))) fc None m (seg_rom psegsS)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_st in ZS, K. unfold di_s1, di_x in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  r30_cut DS.    
   
  do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (sx32_small (Z.shiftl 1 wb9)) by (apply shl1_range; lia).
  apply K; assumption.
Qed.

Lemma init2_seg3 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W P : Z) (fs8 : word) (body : list byte),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegsS m pv (zs_st S) -> rw_cells psegsS m S (di_s2 body pv wr wb9 ml W) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegsS m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegsS m1 pv (zs_st S) -> rw_cells psegsS m1 S (di_s3 body pv wr wb9 ml W P) ->
     munch [(S, S + 5968)] m m1 -> wmono psegsS m m1 ->
     evt psegsS Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 (ml + 7))) (Z_to_bv 64 2) (Z_to_bv 64 0) (Z_to_bv 64 AddrPS.f_fa_zalloc_hook) a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x234))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 P)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))) fc None m (seg_rom psegsS)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_st in ZS, K. unfold di_s2, di_x in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  r30_cut DS.    
   
  do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (sx32_small (Z.shiftl 1 (ml + 7))) by (apply shl1_range; lia).
  apply K; assumption.
Qed.

Lemma init2_seg4 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W P H : Z) (fs8 : word) (body : list byte),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegsS m pv (zs_st S) -> rw_cells psegsS m S (di_s3 body pv wr wb9 ml W P) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall m1 : mem,
     mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegsS m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegsS m1 pv (zs_st S) -> rw_cells psegsS m1 S (di_s4 body pv wr wb9 ml W P H) ->
     munch [(S, S + 5968)] m m1 -> wmono psegsS m m1 ->
     evt psegsS Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 (ml + 6))) (Z_to_bv 64 4) (Z_to_bv 64 AddrPS.f_fa_zalloc_hook) a4 a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x258))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 H)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))) fc None m (seg_rom psegsS)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_st in ZS, K. unfold di_s3, di_x in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  r30_cut DS.    
   
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (sllw_64 ml) in * by lia.
  apply K; assumption.
Qed.

 






 
Lemma init2_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W P H B : Z) (fs8 : word) (body : list byte),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  (pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) -> (S + 5968 <= AddrPS.img_lo \/ AddrPS.img_hi <= S) ->
  ro_cells psegsS m AddrPS.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrPS.d_z_errmsg)] ->
  ro_cells psegsS m (addr! (AddrPS.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrPS.d_lit_zerr_insufficient_memory)] ->
  rw_cells psegsS m pv (zs_st S) -> rw_cells psegsS m S (di_s5 body pv 42 wr wb9 ml W P H B) ->
  (forall m1 : mem,
     mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegsS m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegsS m1 pv (zs_fail S) -> rw_cells psegsS m1 S (di_s5 body pv 666 wr wb9 ml W P H B) ->
     munch [(S, S + 5968); (pv + 48, pv + 56)] m m1 -> wmono psegsS m m1 ->
     evt psegsS Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x304))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 AddrPS.d_lit_zerr_insufficient_memory)
                a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_deflateEnd) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) a0
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x2e4))) fc None m (seg_rom psegsS)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS PVI SI GOT ZE ZS DS K.
  unfold zs_st in ZS. unfold zs_fail in K. unfold di_s5, di_x in DS, K. unfold di_frame in FR, K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968); (pv + 48, pv + 56)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  r30_cut DS.    
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.    
  r30_join DS.
  apply K; assumption.
Qed.

 
Lemma init2_seg5 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml w wb9 st0 W P H B : Z) (fs8 : word) (body : list byte),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegsS m pv (zs_st S) -> rw_cells psegsS m S (di_s4 body pv wr wb9 ml W P H) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 -> 0 <= W < 2^64 -> 0 <= P < 2^64 -> 0 <= H < 2^64 -> 0 <= B -> B + 2^20 <= 2^64 ->
  (pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) -> (S + 5968 <= AddrPS.img_lo \/ AddrPS.img_hi <= S) ->
  ro_cells psegsS m AddrPS.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrPS.d_z_errmsg)] ->
  ro_cells psegsS m (addr! (AddrPS.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrPS.d_lit_zerr_insufficient_memory)] ->
   
  (forall m1 : mem,
     mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegsS m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegsS m1 pv (zs_fail S) -> rw_cells psegsS m1 S (di_s5 body pv 666 wr wb9 ml W P H B) ->
     munch [(S, S + 5968); (pv + 48, pv + 56)] m m1 -> wmono psegsS m m1 ->
     (W = 0 \/ P = 0 \/ H = 0 \/ B = 0) ->
     forall a2' a3' : word,
     evt psegsS Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x304))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 AddrPS.d_lit_zerr_insufficient_memory)
                a2' a3' a4 a5 a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_deflateEnd) fc None m1 (seg_rom psegsS))) ->
   
  (forall (m1 : mem) (a1' a2' a3' : word),
     mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp) ->
     rw_cells psegsS m1 pv (zs_st S) -> rw_cells psegsS m1 S (di_ok body pv wr wb9 ml lv st0 W P H B) ->
     munch [(S, S + 5968); (pv + 48, pv + 56)] m m1 -> wmono psegsS m m1 ->
     W <> 0 -> P <> 0 -> H <> 0 -> B <> 0 ->
     evt psegsS Q
       (MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 pv) a1' a2' a3' a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7
                fs8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_deflateReset) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 B)
           a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 w)
           (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) fc None m (seg_rom psegsS)).
Proof.
  intros until body. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR WR PR HR B0 BH PVI SI GOT ZE KF KO.
  unfold zs_st in ZS. unfold di_s4, di_x in DS. pose proof FR as FR0. unfold di_frame in FR. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(S, S + 5968); (pv + 48, pv + 56)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  r30_cut DS.    
   
  do 2 zstep. do 2 zstep. do 2 zstep.
  r30_join DS.
  rewrite (pbs_val ml), (zx32_lbs ml) in * by lia.
  pose proof (lbs_range ml MLR) as LBR.
   
  assert (FAIL : forall (m0 : mem) (a0 a1 a2 a3 : word), W = 0 \/ P = 0 \/ H = 0 \/ B = 0 ->
            mem_inv psegsS m0 -> stk psegsS m0 lo (bv_unsigned sp + -80) ->
            rw_cells psegsS m0 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
            rw_cells psegsS m0 pv (zs_st S) -> rw_cells psegsS m0 S (di_s5 body pv 42 wr wb9 ml W P H B) ->
            ro_cells psegsS m0 AddrPS.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrPS.d_z_errmsg)] ->
            ro_cells psegsS m0 (addr! (AddrPS.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrPS.d_lit_zerr_insufficient_memory)] ->
            munch [(S, S + 5968); (pv + 48, pv + 56)] m m0 -> wmono psegsS m m0 ->
            evt psegsS Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) a0
                     a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr)
                     (Z_to_bv 64 w) (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x2e4))) fc None m0 (seg_rom psegsS))).
  { intros mq a0 a1q a2q a3q NUL MIq STq FRq ZSq DSq GOTq ZEq MUq WMq.
    eapply (init2_fail Q mq F fc ra sp gp tp t0 t1 t2 a0 a1q a2q a3q a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6
              fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 lo pv S lv wr ml w wb9 st0 W P H B fs8 body); try assumption.
    intros mr MIr STr FRr ZSr DSr MUr WMr.
    exact (KF mr MIr STr FRr ZSr DSr (munch_trans _ _ _ _ MUq MUr) (wmono_trans _ _ _ _ WMq WMr) NUL a2q a3q). }
  destruct (Z.eq_dec W 0) as [W0|W0].
  { bto BW. apply FAIL; [left; exact W0| assumption ..]. }
  bfo BW.
   
  zstep. zstep.
  destruct (Z.eq_dec P 0) as [P0|P0].
  { bto BP. apply FAIL; [right; left; exact P0| assumption ..]. }
  bfo BP.
   
  zstep. zstep.
  destruct (Z.eq_dec H 0) as [H0|H0].
  { bto BH'. apply FAIL; [right; right; left; exact H0| assumption ..]. }
  bfo BH'.
   
  zstep.
  destruct (Z.eq_dec B 0) as [B00|B00].
  { bto BB. apply FAIL; [right; right; right; exact B00| assumption ..]. }
  bfo BB.
  r30_cut DS.    
   
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
  do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. zstep.
  r30_join DS.
  rewrite symend_val in *.
  release_frame FR ST (bv_unsigned sp).
  eapply KO; try eassumption.
Qed.

 
Lemma init2_seg6 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo : Z) (fs8 : word),
  stk psegsS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  evt psegsS (fun ms' => ms' = MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 (-4)) a1 a2 a3 a4 a5 a6 a7
                                        fs2 fs3 fs4 fs5 fs6 fs7 fs8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc fra) fc None m (seg_rom psegsS) /\ stk psegsS m lo (bv_unsigned sp))
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x304))) fc None m (seg_rom psegsS)).
Proof.
  intros until fs8. intros ST LOSP FR.
   
  zstep.
  exact (init2_ret m F fc fra sp gp tp t0 t1 t2 fs0 fs1 _ a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7 fs8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 s5 s6 s7 lo s8 ST LOSP FR).
Qed.

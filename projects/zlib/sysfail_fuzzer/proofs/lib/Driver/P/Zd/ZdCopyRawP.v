(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SymPS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdModelU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRawU.    
Import ZdRawU(dstatus_ok).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdInitRawU.    
Import ZdInitRawU(sx32_small).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiCopyWalkP ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.    



Lemma r30d_sz1 : forall x, Z.of_nat (cells_size [CB 2728 x]) = 2728.
Proof. intros x. reflexivity. Qed.
Lemma r30d_sz2 : forall y, Z.of_nat (cells_size [CB 2880 y]) = 2880.
Proof. intros y. reflexivity. Qed.

Lemma r30d_cut5 : forall segs m A pre x mid y post n1 n2,
  Z.of_nat (cells_size pre) = n1 -> Z.of_nat (cells_size mid) = n2 ->
  rw_cells segs m A (pre ++ CB 2728 x :: mid ++ CB 2880 y :: post) ->
  rw_cells segs m A pre /\ rw_cells segs m (A + n1) [CB 2728 x] /\ rw_cells segs m (A + n1 + 2728) mid /\
  rw_cells segs m (A + n1 + 2728 + n2) [CB 2880 y] /\ rw_cells segs m (A + n1 + 2728 + n2 + 2880) post.
Proof.
  intros segs m A pre x mid y post n1 n2 E1 E2 H.
  apply (proj1 (Startup_kit.rw_cells_app segs m A pre _)) in H. destruct H as [H1 H]. rewrite E1 in H.
  change (CB 2728 x :: mid ++ CB 2880 y :: post) with ([CB 2728 x] ++ (mid ++ CB 2880 y :: post)) in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n1) _ _)) in H. destruct H as [H2 H]. rewrite r30d_sz1 in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n1 + 2728) mid _)) in H. destruct H as [H3 H]. rewrite E2 in H.
  change (CB 2880 y :: post) with ([CB 2880 y] ++ post) in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n1 + 2728 + n2) _ post)) in H. destruct H as [H4 H5].
  rewrite r30d_sz2 in H5.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4| exact H5].
Qed.

Lemma r30d_join5 : forall segs m A pre x mid y post n1 n2,
  rw_cells segs m A pre -> rw_cells segs m (A + n1) [CB 2728 x] -> rw_cells segs m (A + n1 + 2728) mid ->
  rw_cells segs m (A + n1 + 2728 + n2) [CB 2880 y] -> rw_cells segs m (A + n1 + 2728 + n2 + 2880) post ->
  Z.of_nat (cells_size pre) = n1 -> Z.of_nat (cells_size mid) = n2 ->
  rw_cells segs m A (pre ++ CB 2728 x :: mid ++ CB 2880 y :: post).
Proof.
  intros segs m A pre x mid y post n1 n2 H1 H2 H3 H4 H5 E1 E2.
  apply (proj2 (Startup_kit.rw_cells_app segs m A pre _)). split; [exact H1|]. rewrite E1.
  change (CB 2728 x :: mid ++ CB 2880 y :: post) with ([CB 2728 x] ++ (mid ++ CB 2880 y :: post)).
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n1) _ _)). split; [exact H2|]. rewrite r30d_sz1.
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n1 + 2728) mid _)). split; [exact H3|]. rewrite E2.
  change (CB 2880 y :: post) with ([CB 2880 y] ++ post).
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n1 + 2728 + n2) _ post)). split; [exact H4|].
  rewrite r30d_sz2. exact H5.
Qed.

Local Ltac r30d_pre l :=
  lazymatch l with
  | CB 2728 _ :: _ => constr:(@nil cell)
  | ?c :: ?t => let p := r30d_pre t in constr:(c :: p)
  end.
Local Ltac r30d_from1 l :=
  lazymatch l with
  | CB 2728 ?x :: ?t => constr:((x, t))
  | _ :: ?t => r30d_from1 t
  end.
Local Ltac r30d_mid l :=
  lazymatch l with
  | CB 2880 _ :: _ => constr:(@nil cell)
  | ?c :: ?t => let p := r30d_mid t in constr:(c :: p)
  end.
Local Ltac r30d_from2 l :=
  lazymatch l with
  | CB 2880 ?y :: ?t => constr:((y, t))
  | _ :: ?t => r30d_from2 t
  end.
Local Ltac r30d_cut H :=
  lazymatch type of H with rw_cells ?sg ?mm ?A ?l =>
    let pre := r30d_pre l in
    let r1 := r30d_from1 l in
    lazymatch r1 with (?x, ?t1) =>
    let mid := r30d_mid t1 in
    let r2 := r30d_from2 t1 in
    lazymatch r2 with (?y, ?post) =>
      let n1 := eval vm_compute in (Z.of_nat (cells_size pre)) in
      let n2 := eval vm_compute in (Z.of_nat (cells_size mid)) in
      let b1 := eval vm_compute in (n1 + 2728) in
      let b2 := eval vm_compute in (n1 + 2728 + n2) in
      let b3 := eval vm_compute in (n1 + 2728 + n2 + 2880) in
      let HL := fresh "R30L" in let HX := fresh "R30X" in let HM := fresh "R30M" in
      let HY := fresh "R30Y" in let HH := fresh "R30H" in
      let MU := fresh "R30MU" in let WM := fresh "R30WM" in
      change l with (pre ++ CB 2728 x :: mid ++ CB 2880 y :: post) in H;
      destruct (r30d_cut5 sg mm A pre x mid y post n1 n2 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) H)
        as (HL & HX & HM & HY & HH);
      clear H;
      replace (A + n1 + 2728) with (A + b1) in HM by lia;
      replace (A + n1 + 2728 + n2) with (A + b2) in HY by lia;
      replace (A + n1 + 2728 + n2 + 2880) with (A + b3) in HH by lia;
      change (rw_cells sg mm (A + n1) [CB 2728 x]) with (id (rw_cells sg mm (A + n1) [CB 2728 x])) in HX;
      change (rw_cells sg mm (A + b2) [CB 2880 y]) with (id (rw_cells sg mm (A + b2) [CB 2880 y])) in HY;
      pose proof (munch_refl [(0, A + n1); (A + b1, A + b2); (A + b3, 2^64)] mm) as MU;
      pose proof (wmono_refl sg mm) as WM
    end end
  end.


Local Ltac r30d_join H A :=
  lazymatch goal with HX : id (rw_cells ?sg ?m0 (A + ?n1) [CB 2728 ?x]) |- _ =>
  lazymatch goal with HY : id (rw_cells sg m0 (A + ?b2) [CB 2880 ?y]) |- _ =>
    let b1 := eval vm_compute in (n1 + 2728) in
    let b3 := eval vm_compute in (b2 + 2880) in
    let n2 := eval vm_compute in (b2 - n1 - 2728) in
    lazymatch goal with MU : munch [(0, A + n1); (A + b1, A + b2); (A + b3, 2^64)] m0 ?mN |- _ =>
    lazymatch goal with WM : wmono sg m0 mN |- _ =>
    lazymatch goal with HL : rw_cells sg mN A _ |- _ =>
    lazymatch goal with HM : rw_cells sg mN (A + b1) _ |- _ =>
    lazymatch goal with HH : rw_cells sg mN (A + b3) _ |- _ =>
      unfold id in HX, HY;
      let X1 := fresh "R30X1" in let Y1 := fresh "R30Y1" in
      pose proof (rw_cells_transport sg _ m0 mN (A + n1) _ HX MU WM
                    ltac:(rewrite r30d_sz1; cbn [disjoint_from]; lia)) as X1;
      pose proof (rw_cells_transport sg _ m0 mN (A + b2) _ HY MU WM
                    ltac:(rewrite r30d_sz2; cbn [disjoint_from]; lia)) as Y1;
      replace (A + b1) with (A + n1 + 2728) in HM by lia;
      replace (A + b2) with (A + n1 + 2728 + n2) in Y1 by lia;
      replace (A + b3) with (A + n1 + 2728 + n2 + 2880) in HH by lia;
      pose proof (r30d_join5 sg mN A _ _ _ _ _ n1 n2 HL X1 HM Y1 HH ltac:(vm_compute; reflexivity)
                    ltac:(vm_compute; reflexivity)) as H;
      cbn [app] in H;
      clear HL HX HM HY HH X1 Y1 MU
    end end end end end
  end end.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

 
Definition dc_frame (j : list byte) (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : list cell :=
  [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].



Record dcs : Type := DCS {
  c_strm : Z; c_st : Z; c_b1 : list byte; c_pb : Z; c_b2 : list byte; c_po : Z; c_pn : Z; c_b3 : list byte; c_ws : Z;
  c_b4 : list byte; c_win : Z; c_b5 : list byte; c_prv : Z; c_hd : Z; c_b6 : list byte; c_hs : Z; c_b6a : list byte;
  c_ss : Z; c_b7 : list byte; c_ld : Z; c_b8 : list byte; c_dd : Z; c_b9 : list byte; c_bd : Z; c_b10 : list byte;
  c_b11 : list byte; c_sb : Z; c_lb : Z; c_sn : Z; c_b12 : list byte; c_ins : Z; c_b13 : list byte; c_hw : Z;
  c_sl : Z; c_b14 : list byte }.

Definition dc_cells (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_strm c)); C4 (Z_to_bv 64 (c_st c)); CB 4 (c_b1 c); C8 (Z_to_bv 64 (c_pb c)); CB 8 (c_b2 c);
   C8 (Z_to_bv 64 (c_po c)); C8 (Z_to_bv 64 (c_pn c)); CB 32 (c_b3 c); C4 (Z_to_bv 64 (c_ws c)); CB 12 (c_b4 c);
   C8 (Z_to_bv 64 (c_win c)); CB 8 (c_b5 c); C8 (Z_to_bv 64 (c_prv c)); C8 (Z_to_bv 64 (c_hd c)); CB 4 (c_b6 c);
   C4 (Z_to_bv 64 (c_hs c)); CB 36 (c_b6a c); C4 (Z_to_bv 64 (c_ss c)); CB 2728 (c_b7 c);
   C8 (Z_to_bv 64 (c_ld c)); CB 16 (c_b8 c); C8 (Z_to_bv 64 (c_dd c)); CB 16 (c_b9 c);
   C8 (Z_to_bv 64 (c_bd c)); CB 48 (c_b10 c); CB 2880 (c_b11 c); C8 (Z_to_bv 64 (c_sb c)); C4 (Z_to_bv 64 (c_lb c));
   C4 (Z_to_bv 64 (c_sn c)); CB 28 (c_b12 c); C4 (Z_to_bv 64 (c_ins c)); CB 16 (c_b13 c); C8 (Z_to_bv 64 (c_hw c));
   C4 (Z_to_bv 64 (c_sl c)); CB 4 (c_b14 c)].

Lemma dc_cells_size : forall c, cells_size (dc_cells c) = 5968%nat.
Proof. intros c. reflexivity. Qed.

 
Definition dc_set (c : dcs) (strm pb po win prv hd ld dd bd sb : Z) : dcs :=
  DCS strm (c_st c) (c_b1 c) pb (c_b2 c) po (c_pn c) (c_b3 c) (c_ws c) (c_b4 c) win (c_b5 c) prv hd (c_b6 c) (c_hs c)
      (c_b6a c) (c_ss c) (c_b7 c) ld (c_b8 c) dd (c_b9 c) bd (c_b10 c) (c_b11 c) sb (c_lb c) (c_sn c) (c_b12 c)
      (c_ins c) (c_b13 c) (c_hw c) (c_sl c) (c_b14 c).

 
Definition dc_win (c : dcs) (W : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) W (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_prv (c : dcs) (P : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) P (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_hd (c : dcs) (H : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) (c_prv c) H (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_pbuf (c : dcs) (B : Z) : dcs :=
  dc_set c (c_strm c) B (c_po c) (c_win c) (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).

Ltac dc_unfold H := unfold dc_cells, dc_win, dc_prv, dc_hd, dc_pbuf, dc_set in H;
  cbn [c_strm c_st c_b1 c_pb c_b2 c_po c_pn c_b3 c_ws c_b4 c_win c_b5 c_prv c_hd c_b6 c_hs c_b6a c_ss c_b7 c_ld c_b8
       c_dd c_b9 c_bd c_b10 c_b11 c_sb c_lb c_sn c_b12 c_ins c_b13 c_hw c_sl c_b14] in H.

Section A.
  Context {rc : runConstT}.

 



Lemma dc_seg0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv pd S st za zf opq : Z) (z0 z1 : list byte),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < pd -> pd + 2^8 <= 2^64 ->
  0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegsS m pv (zs_cells z0 S za zf opq z1) -> 0 < za < 2^64 -> 0 < zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegsS m S [C8 (Z_to_bv 64 pv)] -> rw_cells psegsS m (S + 8) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  (forall (m1 : mem) (j : list byte) (a4' a5' a6' : word),
     mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegsS m1 (bv_unsigned sp + -80) (dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
     munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 -> wmono psegsS m m1 ->
     evt psegsS Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 (Z_to_bv 64 S)
                (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 5968) (Z_to_bv 64 za) a4' a5' a6' a7
                (Z_to_bv 64 pv) (Z_to_bv 64 5968) s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0xc8))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pd) (Z_to_bv 64 pv) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflateCopy) fc None m (seg_rom psegsS)).
Proof.
  intros until z1. intros MI ST LOSP PV0 PVH PV8 PD0 PDH S0 SH S8 PVS SS ZS ZA ZF OPQ SST SSt SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  apply zs_cells_split in ZS. destruct ZS as (_ & ZST & ZZA & ZZF & ZOP & _).
  unfold dc_frame in K.
  carve_frame 80%nat ST.
   
  zstep. zstep. zstep. br_f B00. try clear B00.
   
  do 5 zstep.    
  do 5 zstep.
   
  zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_t B6. try clear B6.
   
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a5' a6' : word,
      evt psegsS Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 (Z_to_bv 64 S) (Z_to_bv 64 (-2)) (Z_to_bv 64 pv)
                 (Z_to_bv 64 pd) (Z_to_bv 64 za) (Z_to_bv 64 st) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0xac))) fc None M0 (seg_rom psegsS)))
  end.
  { intros a5' a6'.
     
    do 7 zstep.
    eapply K; eassumption. }
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
   
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
   
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_f B9. try clear B9. zstep. apply TAIL. }
   
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

 
 

Lemma dc_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (ra' s0' s1' s2' s3' s4' s5' s6' s7' : word) (lo : Z) (j : list byte),
  stk psegsS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -80) (dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  evt psegsS (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc ra) fc None m (seg_rom psegsS) /\ stk psegsS m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5'
             s6' s7' s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x5c))) fc None m (seg_rom psegsS)).
Proof.
  intros until j. intros ST LOSP FR. unfold dc_frame in FR. pose proof (proj1 ST) as LO0.
   
  do 11 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

 



Definition dc_fail_post (F : bvmap 5 word) (fc : bv 32)
    (fra sp gp tp t0 t1 t2 fs0 fs1 a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pd : Z) (m : mem) (ms' : machine_state) : Prop :=
  exists m' : mem,
    ms' = MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 (-4)) a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc fra) fc None m' (seg_rom psegsS)
    /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp)
    /\ rw_cells psegsS m' (pd + 56) [C8 (Z_to_bv 64 0)]
    /\ munch [(pd + 56, pd + 64)] m m' /\ wmono psegsS m m'.

Lemma dc_fail_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 dst : word) (lo pd : Z) (j : list byte),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -80) (dc_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 -> (pd + 112 <= lo \/ bv_unsigned sp <= pd) ->
  rw_cells psegsS m (pd + 56) [C8 dst] ->
  evt psegsS (dc_fail_post F fc fra sp gp tp t0 t1 t2 fs0 fs1 a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7
               s8 s9 s10 s11 t3 t4 t5 t6 lo pd m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2c8))) fc None m (seg_rom psegsS)).
Proof.
  intros until j. intros MI ST LOSP FR PD0 PDH PD8 PDS DC. unfold dc_frame in FR.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(pd + 56, pd + 64)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep.
   
  do 11 zstep.
  apply evt_done. unfold dc_fail_post. eexists.
  split; [reflexivity|].
  split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|].
  split; [eassumption|]. split; eassumption.
Qed.

 



Lemma dc_seg1_null : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 dst : word) (lo pd : Z) (j : list byte),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -80) (dc_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 -> (pd + 112 <= lo \/ bv_unsigned sp <= pd) ->
  rw_cells psegsS m (pd + 56) [C8 dst] ->
  evt psegsS (dc_fail_post F fc fra sp gp tp t0 t1 t2 fs0 fs1 a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7
               s8 s9 s10 s11 t3 t4 t5 t6 lo pd m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0xcc))) fc None m (seg_rom psegsS)).
Proof.
  intros until j. intros MI ST LOSP FR PD0 PDH PD8 PDS DC.
   
  zstep. br_t B0. try clear B0.
  exact (dc_fail_ret m F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 dst lo pd j MI ST LOSP FR PD0 PDH PD8 PDS DC).
Qed.

Lemma dc_seg1 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv pd S NS za zf opq : Z) (z0 z1 body : list byte) (c : dcs),
  mem_inv psegsS m ->
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < S -> S + 2^13 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> NS mod 8 = 0 ->
  (pv + 112 <= NS \/ NS + 5968 <= pv) -> (S + 5968 <= NS \/ NS + 5968 <= S) ->
  rw_cells psegsS m pv (zs_cells z0 S za zf opq z1) -> 0 <= za < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegsS m S (dc_cells c) -> -2^31 <= c_ws c < 2^31 ->
  rw_cells psegsS m NS [CB 5968 body] ->
  (forall (m1 : mem) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegsS m1 ->
     rw_cells psegsS m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegsS m1 S (dc_cells c) ->
     rw_cells psegsS m1 NS (dc_cells c) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegsS m m1 ->
     evt psegsS Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0xf0))) sp gp tp t0' t1' t2'
                (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 opq) (Z_to_bv 64 (c_ws c)) (Z_to_bv 64 2) (Z_to_bv 64 za)
                a4' a5' a6' a7' (Z_to_bv 64 pv) (Z_to_bv 64 5968) (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 pd)
                s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x100))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 S) (Z_to_bv 64 NS) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) (Z_to_bv 64 5968) s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0xcc))) fc None m (seg_rom psegsS)).
Proof.
  intros until c. intros MI PV0 PVH S0 SH N0 NH N8 PVN SN ZV ZA OPQ SC WSR NB K.
  unfold zs_cells in ZV, K.
  assert (SCh : hide (rw_cells psegsS m S (dc_cells c))) by exact SC. clear SC.
  assert (NBh : hide (rw_cells psegsS m NS [CB 5968 body])) by exact NB. clear NB.
   
  zstep. br_f B0. try clear B0.
   
  do 8 zstep.
  unfold hide in SCh, NBh.
  eapply memcpy_Z with (D := NS) (Sr := S) (n := 5968) (src := cells_bytes (dc_cells c)) (junk := body);
    [lia | lia | lia | lia | lia | exact (rw_cells_bytes_at _ _ _ _ SCh)
    | rewrite cells_bytes_length by (eapply rw_cells_wf; exact SCh); rewrite dc_cells_size; reflexivity
    | exact NBh | lia | assumption | ].
  intros t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m2 MU2 WM2 MI2 DST2 SRC2.
  rewrite (ret_pc_even (symaddr ((SymPS.s_deflateCopy + 0xf0)%Z))) by lia.
   
  assert (NC2 : rw_cells psegsS m2 NS (dc_cells c))
    by (eapply recast_CB; [exact DST2 | eapply rw_cells_wf; exact SCh | reflexivity | rewrite dc_cells_size; reflexivity]).
  clear DST2.
  assert (ZV2 : rw_cells psegsS m2 pv [CB 56 z0; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf);
                                       C8 (Z_to_bv 64 opq); CB 24 z1])
    by (eapply rw_cells_transport_n with (n := 112); [reflexivity | exact ZV | exact MU2 | exact WM2 | cbn [disjoint_from]; lia]).
  assert (SC2 : hide (rw_cells psegsS m2 S (dc_cells c)))
    by (unfold hide; eapply rw_cells_transport_n with (n := 5968);
        [rewrite dc_cells_size; reflexivity | exact SCh | exact MU2 | exact WM2 | cbn [disjoint_from]; lia]).
  assert (NC2k : hide (rw_cells psegsS m2 NS (dc_cells c))) by exact NC2.
  clear SRC2 SCh NBh ZV MI.
  unfold dc_cells in NC2.
   
  do 3 zstep. rewrite (sx32_small (c_ws c)) by lia.
  zstep.
  unfold hide in SC2, NC2k.
  apply K; assumption.
Qed.

 



Lemma dc_seg2 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq W : Z) (z0 z1 : list byte) (c : dcs),
  mem_inv psegsS m -> 0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= W < 2^64 ->
  (pv + 112 <= NS \/ NS + 5968 <= pv) ->
  rw_cells psegsS m pv (zs_cells z0 S za zf opq z1) -> 0 <= za < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegsS m NS (dc_cells c) -> -2^31 <= c_ws c < 2^31 ->
  (forall m1 : mem,
     rw_cells psegsS m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegsS m1 NS (dc_cells (dc_win c W)) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 ->
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_ws c)) (Z_to_bv 64 2)
                (Z_to_bv 64 opq) (Z_to_bv 64 za) a5 a6 a7 (Z_to_bv 64 pv) s3 s4
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x11c))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 W) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x104))) fc None m (seg_rom psegsS)).
Proof.
  intros until c. intros MI PV0 PVH N0 NH WR PVN ZV ZA OPQ NC WSR K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold zs_cells in ZV, K. dc_unfold NC. dc_unfold K.
   
  do 3 zstep. rewrite (sx32_small (c_ws c)) by lia.
  r30d_cut NC.    
  do 3 zstep.
  r30d_join NC NS.
  apply K; assumption.
Qed.

Lemma dc_seg3 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq P : Z) (z0 z1 : list byte) (c : dcs),
  mem_inv psegsS m -> 0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= P < 2^64 ->
  (pv + 112 <= NS \/ NS + 5968 <= pv) ->
  rw_cells psegsS m pv (zs_cells z0 S za zf opq z1) -> 0 <= za < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegsS m NS (dc_cells c) -> -2^31 <= c_hs c < 2^31 ->
  (forall m1 : mem,
     rw_cells psegsS m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegsS m1 NS (dc_cells (dc_prv c P)) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 ->
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_hs c)) (Z_to_bv 64 2)
                (Z_to_bv 64 opq) (Z_to_bv 64 za) a5 a6 a7 (Z_to_bv 64 pv) s3 s4
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x138))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 P) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x120))) fc None m (seg_rom psegsS)).
Proof.
  intros until c. intros MI PV0 PVH N0 NH PR PVN ZV ZA OPQ NC HSR K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold zs_cells in ZV, K. dc_unfold NC. dc_unfold K.
   
  do 3 zstep. rewrite (sx32_small (c_hs c)) by lia.
  r30d_cut NC.    
  do 3 zstep.
  r30d_join NC NS.
  apply K; assumption.
Qed.

Lemma dc_seg4 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq H : Z) (z0 z1 : list byte) (c : dcs),
  mem_inv psegsS m -> 0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= H < 2^64 ->
  (pv + 112 <= NS \/ NS + 5968 <= pv) ->
  rw_cells psegsS m pv (zs_cells z0 S za zf opq z1) -> 0 <= za < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegsS m NS (dc_cells c) -> -2^31 <= c_lb c < 2^31 ->
  (forall m1 : mem,
     rw_cells psegsS m1 pv (zs_cells z0 S za zf opq z1) -> rw_cells psegsS m1 NS (dc_cells (dc_hd c H)) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 ->
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_lb c)) (Z_to_bv 64 4)
                (Z_to_bv 64 opq) (Z_to_bv 64 za) a5 a6 a7 (Z_to_bv 64 pv) s3 (Z_to_bv 64 (NS + 5888))
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x154))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 H) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 (Z_to_bv 64 (NS + 5888)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x13c))) fc None m (seg_rom psegsS)).
Proof.
  intros until c. intros MI PV0 PVH N0 NH HR PVN ZV ZA OPQ NC LBR K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold zs_cells in ZV, K. dc_unfold NC. dc_unfold K.
   
  do 3 zstep. rewrite (sx32_small (c_lb c)) by lia.
  r30d_cut NC.    
  do 3 zstep.
  r30d_join NC NS.
  apply K; assumption.
Qed.

 



Lemma dc_seg5_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (NS B : Z) (c : dcs),
  mem_inv psegsS m -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= B < 2^64 ->
  0 <= c_win c < 2^64 -> 0 <= c_prv c < 2^64 -> 0 <= c_hd c < 2^64 ->
  (c_win c = 0 \/ c_prv c = 0 \/ c_hd c = 0 \/ B = 0) ->
  rw_cells psegsS m NS (dc_cells c) ->
  (forall (m1 : mem) (a0' a2' : word),
     rw_cells psegsS m1 NS (dc_cells (dc_pbuf c B)) ->
     munch [(NS, NS + 5968)] m m1 -> wmono psegsS m m1 -> mem_inv psegsS m1 ->
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 a0' (Z_to_bv 64 B) a2' a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x25c))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 B) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x158))) fc None m (seg_rom psegsS)).
Proof.
  intros until c. intros MI N0 NH BR WR PR HR NUL NC K.
  pose proof (munch_refl [(NS, NS + 5968)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  dc_unfold NC. dc_unfold K.
   
  r30d_cut NC.    
  zstep. zstep. zstep. zstep.
  r30d_join NC NS.
  destruct (Z.eq_dec (c_win c) 0) as [W0|W0].
  { rewrite W0 in *. br_t B0. try clear B0. eapply K; eassumption. }
  br_f B0. try clear B0.
   
  zstep. zstep.
  destruct (Z.eq_dec (c_prv c) 0) as [P0|P0].
  { rewrite P0 in *. br_t B1. try clear B1. eapply K; eassumption. }
  br_f B1. try clear B1.
   
  zstep. zstep.
  destruct (Z.eq_dec (c_hd c) 0) as [H0|H0].
  { rewrite H0 in *. br_t B2. try clear B2. eapply K; eassumption. }
  br_f B2. try clear B2.
   
  assert (B0 : B = 0) by lia. subst B.
  zstep. br_t B3. try clear B3. eapply K; eassumption.
Qed.

 



Lemma dc_free_b : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S za zf opq B : Z) (z0 z1 : list byte),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 <= B < 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegsS m pv (zs_cells z0 S za zf opq z1) ->
  (B = 0 ->
   evt psegsS Q
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x26c))) fc None m (seg_rom psegsS))) ->
  (B <> 0 ->
   evt psegsS Q
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 opq) (Z_to_bv 64 B) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x268))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 B) a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x25c))) fc None m (seg_rom psegsS)).
Proof.
  intros until z1. intros PV0 PVH BR ZF OPQ ZV K0 K1. unfold zs_cells in ZV.
   
  zstep.
  destruct (Z.eq_dec B 0) as [E|NE].
  - subst B. br_t B0. try clear B0. apply K0. reflexivity.
  - br_f B0. try clear B0.
     
    zstep. zstep. apply K1. exact NE.
Qed.

Lemma dc_free_h : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte) (c : dcs),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= c_hd c < 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegsS m pv (zs_cells z0 S za zf opq z1) -> rw_cells psegsS m NS (dc_cells c) ->
  (c_hd c = 0 ->
   evt psegsS Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x288))) fc None m (seg_rom psegsS))) ->
  (c_hd c <> 0 ->
   evt psegsS Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_hd c)) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x280))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x26c))) fc None m (seg_rom psegsS)).
Proof.
  intros until c. intros PV0 PVH N0 NH HR ZF OPQ ZV NC K0 K1. unfold zs_cells in ZV. dc_unfold NC.
   
  zstep. zstep. zstep.
  destruct (Z.eq_dec (c_hd c) 0) as [E|NE].
  - rewrite E in *. br_t B0. try clear B0. apply K0. reflexivity.
  - br_f B0. try clear B0.
     
    zstep. zstep. apply K1. exact NE.
Qed.

Lemma dc_free_h_ret : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (pv : Z),
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x288))) fc None m (seg_rom psegsS)) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x284))) fc None m (seg_rom psegsS)).
Proof. intros until pv. intros K. zstep. exact K. Qed.

Lemma dc_free_p : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte) (c : dcs),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= c_prv c < 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegsS m pv (zs_cells z0 S za zf opq z1) -> rw_cells psegsS m NS (dc_cells c) ->
  (c_prv c = 0 ->
   evt psegsS Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegsS))) ->
  (c_prv c <> 0 ->
   evt psegsS Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_prv c)) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x298))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x288))) fc None m (seg_rom psegsS)).
Proof.
  intros until c. intros PV0 PVH N0 NH PR ZF OPQ ZV NC K0 K1. unfold zs_cells in ZV. dc_unfold NC.
   
  zstep. zstep.
  destruct (Z.eq_dec (c_prv c) 0) as [E|NE].
  - rewrite E in *. br_t B0. try clear B0. apply K0. reflexivity.
  - br_f B0. try clear B0.
     
    zstep. zstep. apply K1. exact NE.
Qed.

Lemma dc_free_p_ret : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (pv : Z),
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegsS)) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x29c))) fc None m (seg_rom psegsS)).
Proof. intros until pv. intros K. zstep. exact K. Qed.

Lemma dc_free_w : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte) (c : dcs),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 -> 0 <= c_win c < 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegsS m pv (zs_cells z0 S za zf opq z1) -> rw_cells psegsS m NS (dc_cells c) ->
  (c_win c = 0 ->
   evt psegsS Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2b8))) fc None m (seg_rom psegsS))) ->
  (c_win c <> 0 ->
   evt psegsS Q
     (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 (c_win c)) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
              (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2b0))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegsS)).
Proof.
  intros until c. intros PV0 PVH N0 NH WR ZF OPQ ZV NC K0 K1. unfold zs_cells in ZV. dc_unfold NC.
   
  zstep. zstep.
  destruct (Z.eq_dec (c_win c) 0) as [E|NE].
  - rewrite E in *. br_t B0. try clear B0. apply K0. reflexivity.
  - br_f B0. try clear B0.
     
    zstep. zstep. apply K1. exact NE.
Qed.

Lemma dc_free_w_ret : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (pv : Z),
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2b8))) fc None m (seg_rom psegsS)) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2b4))) fc None m (seg_rom psegsS)).
Proof. intros until pv. intros K. zstep. exact K. Qed.

 
Lemma dc_free_s : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S NS za zf opq : Z) (z0 z1 : list byte),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 <= zf < 2^64 -> 0 <= opq < 2^64 ->
  rw_cells psegsS m pv (zs_cells z0 S za zf opq z1) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 opq) (Z_to_bv 64 NS) (Z_to_bv 64 zf) a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2c4))) fc None m (seg_rom psegsS)) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateCopy + 0x2b8))) fc None m (seg_rom psegsS)).
Proof.
  intros until z1. intros PV0 PVH ZF OPQ ZV K. unfold zs_cells in ZV.
   
  zstep. zstep. zstep. exact K.
Qed.

End A.

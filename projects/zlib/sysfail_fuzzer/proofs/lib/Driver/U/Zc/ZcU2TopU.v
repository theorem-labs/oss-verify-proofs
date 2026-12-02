(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ZcU2TopU to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_tr_kit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma bv_eqb_lit0' : forall e, -2^63 <= e < 2^64 -> bv_eqb (Z_to_bv 64 e) (Z_to_bv 64 0) = (e =? 0).
Proof.
  intros e He. unfold bv_eqb. rewrite !unsigned_lit_wrap. change (2^64)%Z with 18446744073709551616%Z.
  destruct (Z.eqb_spec e 0) as [E|E].
  - subst e. reflexivity.
  - apply Z.eqb_neq. Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_lit : forall x, 0 <= x < 2^32 -> bv_unsigned (zx32 (Z_to_bv 64 x)) = x.
Proof. intros x H. unfold zx32. rewrite (unsigned_lit x) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. Qed.

Lemma bv_eqb_lits_u : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 b) = (a =? b).
Proof.
  intros a b Ha Hb. unfold bv_eqb. rewrite !unsigned_lit by lia. reflexivity.
Qed.

 
Lemma u2_bufcond : forall err tot, -2^31 <= err < 2^31 -> 0 <= tot ->
  bv_eqb (Z_to_bv 64 (Z.land (Z.b2z ((err + 5) mod 18446744073709551616 <? 1)) (Z.b2z (0 <? tot)))) (Z_to_bv 64 0)
  = negb (negb (tot =? 0) && (err =? Z_BUF_ERROR)).
Proof.
  intros err tot E T.
  assert (E1 : ((err + 5) mod 18446744073709551616 <? 1) = (err =? Z_BUF_ERROR)).
  { unfold Z_BUF_ERROR. destruct (Z.eqb_spec err (-5)) as [->|NE]; [reflexivity|].
    apply Z.ltb_ge. Z.div_mod_to_equations. lia. }
  assert (E2 : (0 <? tot) = negb (tot =? 0)).
  { destruct (Z.eqb_spec tot 0) as [->|NE]; [reflexivity| apply Z.ltb_lt; lia]. }
  rewrite E1, E2. destruct (err =? Z_BUF_ERROR), (tot =? 0); reflexivity.
Qed.

Lemma bv_eqb_lits_s : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 b) = (a =? b).
Proof.
  intros a b Ha Hb. unfold bv_eqb. rewrite !unsigned_lit_wrap. change (2^64)%Z with 18446744073709551616%Z.
  destruct (Z.eqb_spec a b) as [->|NE].
  - apply Z.eqb_refl.
  - apply Z.eqb_neq. intro E. apply NE. Z.div_mod_to_equations. lia.
Qed.

 
Lemma u2_negcond : forall lft ao, 0 <= lft < 2^64 -> 0 <= ao < 2^32 ->
  bv_eqb (Z_to_bv 64 lft) (Z_to_bv 64 (0 - ao)) = (wrap64 (lft + ao) =? 0).
Proof.
  intros lft ao L A. unfold bv_eqb. rewrite !unsigned_lit_wrap, ZIface.wrap64_mod.
  change (2^64)%Z with 18446744073709551616%Z. rewrite (Z.mod_small lft) by lia.
  destruct (Z.eqb_spec ((lft + ao) mod 18446744073709551616) 0) as [E|E].
  - apply Z.eqb_eq. Z.div_mod_to_equations. lia.
  - apply Z.eqb_neq. intro E'. apply E. Z.div_mod_to_equations. lia.
Qed.



Lemma u2_or_nz : forall a b, 0 < a < 2^63 -> 0 <= b < 2^64 -> bv_eqb (Z_to_bv 64 (Z.lor a b)) (Z_to_bv 64 0) = false.
Proof.
  intros a b Ha Hb.
  assert (N : Z.lor a b <> 0) by (intro E; apply ZBridge.zb_lor_eq0 in E; lia).
  assert (P : 0 <= Z.lor a b) by (apply Z.lor_nonneg; lia).
  assert (R : Z.lor a b < 2 ^ 64).
  { apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
    apply Z.max_lub_lt; [apply Z.log2_lt_pow2; lia|].
    destruct (Z.eq_dec b 0) as [->|NB]; [cbn; lia| apply Z.log2_lt_pow2; lia]. }
  unfold bv_eqb. rewrite !unsigned_lit by lia. apply Z.eqb_neq. exact N.
Qed.

 
Lemma u2_xor_or_nz : forall e l, -2^31 <= e < 2^31 -> e <> -5 -> 0 <= l < 2^64 ->
  bv_eqb (Z_to_bv 64 (Z.lor (Z.lxor (e mod 18446744073709551616) 18446744073709551611) l)) (Z_to_bv 64 0) = false.
Proof.
  intros e l He Ne Hl.
  assert (EM : 0 <= e mod 18446744073709551616 < 18446744073709551616) by (apply Z.mod_pos_bound; lia).
  set (a := Z.lxor (e mod 18446744073709551616) 18446744073709551611).
  assert (A0 : 0 <= a) by (unfold a; apply Z.lxor_nonneg; split; intros _; lia).
  assert (AN : a <> 0).
  { unfold a. intro E. apply Z.lxor_eq in E. Z.div_mod_to_equations. lia. }
  assert (AR : a < 2 ^ 64).
  { apply Z.log2_lt_pow2; [lia|]. unfold a.
    eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|]. apply Z.max_lub_lt.
    - destruct (Z.eq_dec (e mod 18446744073709551616) 0) as [->|NZ]; [cbn; lia|].
      apply Z.log2_lt_pow2; [lia| change (2 ^ 64) with 18446744073709551616; lia].
    - apply Z.log2_lt_pow2; [lia| change (2 ^ 64) with 18446744073709551616; lia]. }
  assert (N : Z.lor a l <> 0) by (intro E; apply ZBridge.zb_lor_eq0 in E; lia).
  assert (P : 0 <= Z.lor a l) by (apply Z.lor_nonneg; lia).
  assert (R : Z.lor a l < 2 ^ 64).
  { apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
    apply Z.max_lub_lt; [apply Z.log2_lt_pow2; lia|].
    destruct (Z.eq_dec l 0) as [->|NB]; [cbn; lia| apply Z.log2_lt_pow2; lia]. }
  unfold bv_eqb. rewrite !unsigned_lit by lia. apply Z.eqb_neq. exact N.
Qed.

Section Pro14.
  Context {rc : runConstT}.

  

  Lemma u2_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src slc dlen slen : Z),
    mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp) -> lo + 32720 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegsUS m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) -> 0 <= dlen < 2^64 ->
    rw_cells psegsUS m slc [C8 (Z_to_bv 64 slen)] -> 0 < slc -> slc mod 8 = 0 -> slc + 8 <= 2^47 ->
    (bv_unsigned sp <= slc \/ slc + 8 <= lo) -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    0 <= slen < 2^63 -> 0 < dst < 2^63 -> 0 < src < 2^63 ->
    (forall (m1 : mem) (j1 j2 : list byte) (a3' : word),
       mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp + -160) ->
       rw_cells psegsUS m1 (bv_unsigned sp + -160)
         [C8 (Z_to_bv 64 src); C4 (Z_to_bv 64 0); CB 52 j1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
          CB 24 j2; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsUS m1 dlc [C8 (Z_to_bv 64 dlen)] -> rw_cells psegsUS m1 slc [C8 (Z_to_bv 64 slen)] ->
       munch [(bv_unsigned sp + -160, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_uncompress2_z + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -160)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 (bv_unsigned sp + -160)) (Z_to_bv 64 AddrUS.d_lit_zlib_version)
                            (Z_to_bv 64 112) a3' a4 a5 a6 a7
                            (Z_to_bv 64 dst) (Z_to_bv 64 slen) (Z_to_bv 64 dlen) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrUS.f_inflateInit_) fc None m1 (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 slc)
                         a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrUS.f_uncompress2_z) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src slc dlen slen
           MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP DLR SLC S0 S8 SH SSEP DS SLR DSTR SRCR K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -160, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    carve_frame 160%nat ST.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    do 3 zstep. rewrite (bv_eqb_lit0' slc) by lia.
    replace (slc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
     
    do 4 zstep. rewrite (land7_mod8 slc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
     
    zstep. rewrite (bv_eqb_lit0' dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
     
    do 5 zstep.
    first [ lazymatch goal with |- context [bv_eqb (Z_to_bv 64 ?e) (Z_to_bv 64 0)] =>
              replace e with 0
                by (symmetry;
                    repeat match goal with |- context [?a <? 1] =>
                             replace (a <? 1) with false
                               by (symmetry; apply Z.ltb_ge;
                                   first [ lia | rewrite Z.mod_small by lia; lia
                                         | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia;
                                           rewrite Z.mod_small by lia; lia ])
                           end; reflexivity)
            end
          | lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "S4-PROBE u2_pro pc after the source check:" pc end; fail 1 ].
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
     
    do 2 zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
     
    do 2 zstep. rewrite (bv_eqb_lit0' dst) by lia.
    replace (dst =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota delta [negb].
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact (K _ _ _ _ MI ST FR DLC SLC MU WM).
  Qed.

   
  Lemma u2_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP : Z),
    rw_cells psegsUS m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_uncompress2_z + 0x178))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP FR SP0 SPH K.
    do 8 zstep.
    exact K.
  Qed.

   
  Lemma u2_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP rcv : Z),
    rw_cells psegsUS m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    -2^31 <= rcv < 2^31 -> rcv <> 0 ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4'
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_uncompress2_z + 0x8c))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP rcv FR SP0 SPH RCR RC0 K.
     
    zstep. rewrite (bv_eqb_lit0' rcv) by lia.
    replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact RC0). cbv beta iota delta [negb].
    exact (u2_epi Q m F fc _ gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 ra s0 s1 s2 s3 s4 SP FR SP0 SPH K).
  Qed.

  

  Lemma u2_ok0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (no ao : word)
      (SP dlc slc dst len lf : Z),
    mem_inv psegsUS m -> rw_cells psegsUS m (SP + 24) [C8 no] -> rw_cells psegsUS m (SP + 32) [C4 ao] ->
    0 < dst < 2^63 -> 0 <= lf < 2^64 ->
    (forall (m' : mem) (a0' a1' : word), mem_inv psegsUS m' -> munch [(SP + 24, SP + 36)] m m' -> wmono psegsUS m m' ->
       rw_cells psegsUS m' (SP + 24) [C8 (Z_to_bv 64 dst)] -> rw_cells psegsUS m' (SP + 32) [C4 (Z_to_bv 64 0)] ->
       evt psegsUS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) a0' a1' a2 a3 a4 a5 a6 a7
                            (Z_to_bv 64 4294967295) (Z_to_bv 64 len) (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (addr! (AddrUS.f_uncompress2_z + 0xcc))) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 dst) (Z_to_bv 64 len) (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_uncompress2_z + 0x8c))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 no ao SP dlc slc dst len lf
           MI CNO CAO DSTR LFR K.
    pose proof (munch_refl [(SP + 24, SP + 36)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    zstep. replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
     
    do 2 zstep. rewrite (u2_or_nz dst lf DSTR LFR). cbv beta iota delta [negb].
     
    do 5 zstep.
    exact (K _ _ _ MI MU WM CNO CAO).
  Qed.
End Pro14.

Section Exit14.
  Context {rc : runConstT}.

  

  Lemma u2_exit : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SP dlc slc len lf err ai ao slen dl0 : Z),
    mem_inv psegsUS m -> rw_cells psegsUS m (SP + 8) [C4 (Z_to_bv 64 ai)] -> rw_cells psegsUS m (SP + 32) [C4 (Z_to_bv 64 ao)] ->
    rw_cells psegsUS m slc [C8 (Z_to_bv 64 slen)] -> rw_cells psegsUS m dlc [C8 (Z_to_bv 64 dl0)] ->
    0 <= ai < 2^32 -> 0 <= ao < 2^32 -> 0 <= len < 2^64 -> 0 <= lf < 2^64 -> 0 <= slen < 2^64 -> 0 <= dl0 < 2^64 ->
    -2^31 <= err < 2^31 -> 0 <= SP -> SP + 160 <= 2^47 -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    (forall (m' : mem) (a1' a2' a3' s3' : word), mem_inv psegsUS m' ->
       munch [(slc, slc + 8); (dlc, dlc + 8)] m m' -> wmono psegsUS m m' ->
       rw_cells psegsUS m' slc [C8 (Z_to_bv 64 (slen - (len + ai)))] ->
       rw_cells psegsUS m' dlc [C8 (Z_to_bv 64 (dl0 - (lf + ao)))] ->
       s3' = Z_to_bv 64 (len + ai) ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_uncompress2_z + 0x14c))) (Z_to_bv 64 SP) gp tp t0 t1 t2
                            (Z_to_bv 64 err) (Z_to_bv 64 slc) (Z_to_bv 64 SP) a1' a2' a3' a4 a5 a6 a7
                            s2 s3' (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrUS.f_inflateEnd) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 err) a1 a2 a3 a4 a5 a6 a7
                         s2 (Z_to_bv 64 len) (Z_to_bv 64 lf) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_uncompress2_z + 0x118))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           SP dlc slc len lf err ai ao slen dl0 MI CAI CAO SLC DLC AIR AOR LENR LFR SLR DLR ERR SP0 SPH DS K.
    pose proof (munch_refl [(slc, slc + 8); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    

    do 13 zstep.
    rewrite ?(zx32_lit ai AIR), ?(zx32_lit ao AOR) in *.
    refine (K _ _ _ _ _ MI MU WM _ _ _).
    - first [ lazymatch type of SLC with rw_cells _ _ _ [C8 (Z_to_bv 64 ?e)] =>
                refine (eq_ind_r (fun w => rw_cells psegsUS _ slc [C8 w]) SLC _);
                apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
                change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia
              end
            | lazymatch type of SLC with ?T => idtac "S4-PROBE u2_exit slc cell:" T end; fail 1 ].
    - first [ lazymatch type of DLC with rw_cells _ _ _ [C8 (Z_to_bv 64 ?e)] =>
                refine (eq_ind_r (fun w => rw_cells psegsUS _ dlc [C8 w]) DLC _);
                apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
                change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia
              end
            | lazymatch type of DLC with ?T => idtac "S4-PROBE u2_exit dlc cell:" T end; fail 1 ].
    - first [ reflexivity
            | apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
              change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia
            | lazymatch goal with |- ?G => idtac "S4-PROBE u2_exit s3:" G end; fail 1 ].
  Qed.

  

  Lemma u2_rc : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP err ln : Z),
    rw_cells psegsUS m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    -2^31 <= err < 2^31 -> 0 <= ln < 2^64 ->
    (forall a1' : word,
       evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1
                            (Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK
                                         else if err =? Z_NEED_DICT then Z_DATA_ERROR
                                         else if (err =? Z_BUF_ERROR) && (ln =? 0) then Z_DATA_ERROR
                                         else err))
                            a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 err) s1' a0 a1 a2 a3 a4 a5 a6 a7
                         s2' (Z_to_bv 64 ln) s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_uncompress2_z + 0x14c))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP err ln FR SP0 SPH ERR LNR K.
     
    do 2 zstep. rewrite (bv_eqb_lits_s err 1) by lia.
    destruct (Z.eqb_spec err 1) as [E1|N1]; cbv beta iota.
    -  
      zstep. subst err.
      eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
    -  
      do 3 zstep. rewrite (bv_eqb_lits_s err 2) by lia.
      destruct (Z.eqb_spec err 2) as [E2|N2]; cbv beta iota.
      +  
        do 2 zstep. subst err.
        eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
      +  
        do 3 zstep.
        replace (if err =? Z_STREAM_END then Z_OK else if err =? Z_NEED_DICT then Z_DATA_ERROR
                 else if (err =? Z_BUF_ERROR) && (ln =? 0) then Z_DATA_ERROR else err)
          with (if (err =? -5) && (ln =? 0) then -3 else err) in K
          by (unfold Z_STREAM_END, Z_NEED_DICT, Z_BUF_ERROR, Z_DATA_ERROR, Z_OK;
              replace (err =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1);
              replace (err =? 2) with false by (symmetry; apply Z.eqb_neq; exact N2); reflexivity).
        destruct (Z.eqb_spec err (-5)) as [E5|N5]; [destruct (Z.eqb_spec ln 0) as [L0|LN]|];
          cbv beta iota delta [negb andb] in K.
        *  
          subst err. subst ln.
          lazymatch goal with |- context [bv_eqb ?x (Z_to_bv 64 0)] =>
            let b := eval vm_compute in (bv_eqb x (Z_to_bv 64 0)) in change (bv_eqb x (Z_to_bv 64 0)) with b end.
          cbv beta iota delta [negb]. do 2 zstep.
          eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
        *  
          subst err.
          lazymatch goal with |- context [Z.lor ?x ln] => let v := eval vm_compute in x in change x with v end.
          rewrite Z.lor_0_l, (bv_eqb_lit0' ln) by lia.
          replace (ln =? 0) with false by (symmetry; apply Z.eqb_neq; exact LN).
          cbv beta iota delta [negb].
          eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
        *  
          rewrite (u2_xor_or_nz err ln ERR N5 LNR). cbv beta iota delta [negb].
          eapply u2_epi; [exact FR| exact SP0| exact SPH| apply K].
  Qed.
End Exit14.

Section Wrap14.
  Context {rc : runConstT}.

  

  Lemma u2w_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc slc dlen slen : Z),
    mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegsUS m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) ->
    rw_cells psegsUS m slc [C8 (Z_to_bv 64 slen)] -> 0 < slc -> slc mod 8 = 0 -> slc + 8 <= 2^47 ->
    (bv_unsigned sp <= slc \/ slc + 8 <= lo) ->
    (forall (m1 : mem) (j0 : list byte),
       mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp + -48) ->
       rw_cells psegsUS m1 (bv_unsigned sp + -48)
         [CB 8 j0; C8 (Z_to_bv 64 slen); C8 (Z_to_bv 64 dlen); C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsUS m1 dlc [C8 (Z_to_bv 64 dlen)] -> rw_cells psegsUS m1 slc [C8 (Z_to_bv 64 slen)] ->
       munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_uncompress2 + 0x4c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                            (Z_to_bv 64 slc) (Z_to_bv 64 dlc) a0 (Z_to_bv 64 (bv_unsigned sp + -32)) a2
                            (Z_to_bv 64 (bv_unsigned sp + -40)) a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrUS.f_uncompress2_z) fc None m1 (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dlc) a2 (Z_to_bv 64 slc) a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrUS.f_uncompress2) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo dlc slc dlen slen MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP SLC S0 S8 SH SSEP K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    carve_frame 48%nat ST.
     
    do 5 zstep. rewrite (bv_eqb_lit0' dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
     
    do 3 zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
     
    do 4 zstep. rewrite (bv_eqb_lit0' slc) by lia.
    replace (slc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
     
    do 2 zstep. rewrite (land7_mod8 slc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
     
    do 5 zstep.
    exact (K _ _ MI ST FR DLC SLC MU WM).
  Qed.

  Lemma u2w_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 oldd olds : word) (SP dlc slc dl' sl' : Z) (j0 : list byte),
    mem_inv psegsUS m ->
    rw_cells psegsUS m SP [CB 8 j0; C8 (Z_to_bv 64 sl'); C8 (Z_to_bv 64 dl'); C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsUS m dlc [C8 oldd] -> rw_cells psegsUS m slc [C8 olds] ->
    0 <= SP -> SP + 48 <= 2^47 -> 0 < dlc -> dlc + 8 <= 2^47 -> 0 < slc -> slc + 8 <= 2^47 ->
    (SP + 48 <= dlc \/ dlc + 8 <= SP) -> (SP + 48 <= slc \/ slc + 8 <= SP) -> (dlc + 8 <= slc \/ slc + 8 <= dlc) ->
    (forall (m' : mem) (a1' a2' : word), mem_inv psegsUS m' ->
       munch [(slc, slc + 8); (dlc, dlc + 8)] m m' -> wmono psegsUS m m' ->
       rw_cells psegsUS m' dlc [C8 (Z_to_bv 64 dl')] -> rw_cells psegsUS m' slc [C8 (Z_to_bv 64 sl')] ->
       evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP + 48)) gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 slc) (Z_to_bv 64 dlc) a0 a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_uncompress2 + 0x4c))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 oldd olds SP dlc slc dl' sl' j0 MI FR DLC SLC SP0 SPH D0 DH S0 SH DSEP SSEP DS K.
    pose proof (munch_refl [(slc, slc + 8); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    

    do 9 zstep.
    exact (K _ _ _ MI MU WM DLC SLC).
  Qed.

  Lemma uw_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc dlen slen : Z),
    mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegsUS m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) ->
    (forall (m1 : mem),
       mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp + -32) ->
       rw_cells psegsUS m1 (bv_unsigned sp + -32) [C8 (Z_to_bv 64 slen); C8 (Z_to_bv 64 dlen); C8 s0; C8 ra] ->
       rw_cells psegsUS m1 dlc [C8 (Z_to_bv 64 dlen)] ->
       munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_uncompress + 0x34))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) s1 a0 (Z_to_bv 64 (bv_unsigned sp + -24)) a2
                            (Z_to_bv 64 (bv_unsigned sp + -32)) a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrUS.f_uncompress2_z) fc None m1 (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dlc) a2 (Z_to_bv 64 slen) a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrUS.f_uncompress) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo dlc dlen slen MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    carve_frame 32%nat ST.
     
    do 4 zstep. rewrite (bv_eqb_lit0' dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
     
    do 3 zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
     
    do 6 zstep.
    exact (K _ MI ST FR DLC MU WM).
  Qed.

  Lemma uw_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 old sl' : word) (SP dlc dl' : Z),
    mem_inv psegsUS m ->
    rw_cells psegsUS m SP [C8 sl'; C8 (Z_to_bv 64 dl'); C8 s0; C8 ra] -> rw_cells psegsUS m dlc [C8 old] ->
    0 <= SP -> SP + 32 <= 2^47 -> 0 < dlc -> dlc + 8 <= 2^47 -> (SP + 32 <= dlc \/ dlc + 8 <= SP) ->
    (forall (m' : mem) (a1' : word), mem_inv psegsUS m' -> munch [(dlc, dlc + 8)] m m' -> wmono psegsUS m m' ->
       rw_cells psegsUS m' dlc [C8 (Z_to_bv 64 dl')] ->
       evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP + 32)) gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) s1 a0 a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_uncompress + 0x34))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 old sl' SP dlc dl' MI FR DLC SP0 SPH D0 DH DSEP K.
    pose proof (munch_refl [(dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    do 6 zstep.
    exact (K _ _ MI MU WM DLC).
  Qed.
End Wrap14.

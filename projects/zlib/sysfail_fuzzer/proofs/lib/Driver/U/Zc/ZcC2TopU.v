(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState Deflate.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcC2LoopU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma c2_rc_val : forall err, -2^31 <= err < 2^31 ->
  Z.land (Z.land (bv_swrap 32 (Z.b2z (Z.land (err + -1) 18446744073709551615 <? 1) + -1)) 18446744073709551615)
         (Z.land err 18446744073709551615)
  = Z.land (if err =? 1 then 0 else err) 18446744073709551615.
Proof.
  intros err H. destruct (Z.eqb_spec err 1) as [E|E].
  - subst err. reflexivity.
  - assert (L : Z.land (err + -1) 18446744073709551615 <? 1 = false).
    { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.ltb_ge.
      pose proof (Z.div_mod (err + -1) (2^64) ltac:(lia)) as D. pose proof (Z.mod_pos_bound (err + -1) (2^64) ltac:(lia)) as P.
      destruct (Z.eq_dec ((err + -1) mod 2^64) 0) as [Z0|Z0]; [| lia].
      rewrite Z0 in D. exfalso. clear - D H E. lia. }
    rewrite L. replace (bv_swrap 32 (Z.b2z false + -1)) with (-1) by reflexivity.
    replace (Z.land (-1) 18446744073709551615) with 18446744073709551615 by reflexivity.
    rewrite Z.land_comm, <- Z.land_assoc, Z.land_diag. reflexivity.
Qed.

Section Pro.
  Context {rc : runConstT}.

  

  Lemma c2_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src sl dlen level : Z),
    mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp) -> lo + 32736 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegsUS m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) ->
     
    0 < dst < 2^63 -> 0 < src < 2^63 -> 0 <= sl < 2^63 ->
    (forall (m1 : mem) (j0 j1 : list byte),
       mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp + -160) ->
       rw_cells psegsUS m1 (bv_unsigned sp + -160)
         [CB 64 j0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j1; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsUS m1 dlc [C8 (Z_to_bv 64 0)] ->
       munch [(bv_unsigned sp + -160, bv_unsigned sp); (dlc, dlc + 8)] m m1 -> wmono psegsUS m m1 ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_compress2_z + 0x84))) (Z_to_bv 64 (bv_unsigned sp + -160)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) (Z_to_bv 64 dst) (Z_to_bv 64 (bv_unsigned sp + -160)) (Z_to_bv 64 level)
                            (Z_to_bv 64 8) (Z_to_bv 64 15) (Z_to_bv 64 8) (Z_to_bv 64 0) (Z_to_bv 64 AddrUS.d_lit_zlib_version)
                            (Z_to_bv 64 112) (Z_to_bv 64 sl) (Z_to_bv 64 dlen) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrUS.f_deflateInit2_) fc None m1 (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 sl)
                         (Z_to_bv 64 level) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrUS.f_compress2_z) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src sl dlen level
           MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP DSTR SRCR SLR K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -160, bv_unsigned sp); (dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    carve_frame 160%nat ST.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. rewrite (ZcC2LoopU.bv_eqb_lit0 dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
     
    do 6 zstep.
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
          | lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "S4-PROBE c2_pro pc after the source check:" pc end; fail 1 ].
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
     
    zstep. zstep.
    rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
     
    zstep. zstep. rewrite (ZcC2LoopU.bv_eqb_lit0 dst) by lia.
    replace (dst =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota delta [negb].
    

    do 19 zstep.
    exact (K _ _ _ MI ST FR DLC MU WM).
  Qed.

   
  Lemma c2_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP : Z),
    rw_cells psegsUS m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_compress2_z + 0x13c))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP FR SP0 SPH K.
    do 8 zstep.
    exact K.
  Qed.

   
  Lemma c2_fail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP rcv : Z),
    rw_cells psegsUS m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    -2^31 <= rcv < 2^31 -> rcv <> 0 ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4'
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_compress2_z + 0x84))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s0' s1' a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP rcv FR SP0 SPH RCR RC0 K.
    zstep. rewrite (ZcC2LoopU.bv_eqb_lit0 rcv) by lia.
    replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact RC0). cbv beta iota delta [negb].
    exact (c2_epi Q m F fc _ gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 ra s0 s1 s2 s3 s4 SP FR SP0 SPH K).
  Qed.

  

  Lemma c2_ok0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (ni ai no ao : word)
      (SP dlc sl dst src dlen : Z),
    mem_inv psegsUS m -> ZdLawsU.zs_cur m SP ni ai no ao ->
    (forall (m' : mem) (a1' : word), mem_inv psegsUS m' -> munch [(SP, SP + 12); (SP + 24, SP + 36)] m m' -> wmono psegsUS m m' ->
       ZdStmt2DU.zs_cursors m' SP src 0 dst 0 ->
       evt psegsUS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) (Z_to_bv 64 0) a1' a2 a3 a4 a5 a6 a7
                            (Z_to_bv 64 sl) (Z_to_bv 64 dlen) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (addr! (AddrUS.f_compress2_z + 0xc4))) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 sl) (Z_to_bv 64 dlen) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_compress2_z + 0x84))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ni ai no ao SP dlc sl dst src dlen
           MI (CNI & CAI & CNO & CAO) K.
    pose proof (munch_refl [(SP, SP + 12); (SP + 24, SP + 36)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    zstep. replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
     
    do 7 zstep.
    exact (K _ _ MI MU WM (conj CNI (conj CAI (conj CNO CAO)))).
  Qed.

  

  Lemma c2_exit : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (SP dlc dst err n : Z),
    mem_inv psegsUS m -> rw_cells psegsUS m (SP + 24) [C8 (Z_to_bv 64 (dst + n))] -> rw_cells psegsUS m dlc [C8 (Z_to_bv 64 0)] ->
    (forall (m' : mem) (a1' : word), mem_inv psegsUS m' -> munch [(dlc, dlc + 8)] m m' -> wmono psegsUS m m' ->
       rw_cells psegsUS m' dlc [C8 (Z_to_bv 64 n)] ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_compress2_z + 0x12c))) (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 err)
                            (Z_to_bv 64 dst) (Z_to_bv 64 SP) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrUS.f_deflateEnd) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) (Z_to_bv 64 err) a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_compress2_z + 0x114))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP dlc dst err n
           MI NO DLC K.
    pose proof (munch_refl [(dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    do 6 zstep.
    refine (K _ _ MI MU WM _).
    first [ lazymatch type of DLC with rw_cells _ _ _ [C8 (Z_to_bv 64 ?e)] =>
              refine (eq_ind_r (fun w => rw_cells psegsUS _ dlc [C8 w]) DLC _);
              apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
              change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia
            end
          | lazymatch type of DLC with ?T => idtac "S4-PROBE c2_exit cell:" T end; fail 1 ].
  Qed.

   
  Lemma c2_endpost : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 s1 s2 s3 s4 : word) (SP err : Z),
    rw_cells psegsUS m (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> 0 <= SP -> SP + 160 <= 2^47 ->
    -2^31 <= err < 2^31 ->
    (forall a0' : word, a0' = Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK else err) ->
       evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP + 160)) gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                            s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 err) s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4'
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_compress2_z + 0x12c))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 s1 s2 s3 s4 SP err FR SP0 SPH ER K.
     
    do 4 zstep.
    rewrite (c2_rc_val err ER), Z_to_bv_land64.
    exact (c2_epi Q m F fc ra' gp tp t0 t1 t2 (Z_to_bv 64 err) s1' (Z_to_bv 64 (if err =? Z_STREAM_END then Z_OK else err))
                  a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra s0 s1 s2 s3 s4 SP FR SP0 SPH (K _ eq_refl)).
  Qed.

  

  Lemma c2w_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc dlen : Z),
    mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegsUS m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) ->
    (forall (m1 : mem) (j0 : list byte),
       mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp + -32) ->
       rw_cells psegsUS m1 (bv_unsigned sp + -32) [CB 8 j0; C8 (Z_to_bv 64 dlen); C8 s0; C8 ra] ->
       rw_cells psegsUS m1 dlc [C8 (Z_to_bv 64 dlen)] ->
       munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_compress2 + 0x2c))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) s1 a0 (Z_to_bv 64 (bv_unsigned sp + -24)) a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrUS.f_compress2_z) fc None m1 (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dlc) a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrUS.f_compress2) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc dlen
           MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    carve_frame 32%nat ST.
     
    do 4 zstep. rewrite (ZcC2LoopU.bv_eqb_lit0 dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
     
    do 3 zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
     
    do 4 zstep.
    exact (K _ _ MI ST FR DLC MU WM).
  Qed.

  Lemma c2w_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 old : word) (SP dlc dl' : Z) (j0 : list byte),
    mem_inv psegsUS m ->
    rw_cells psegsUS m SP [CB 8 j0; C8 (Z_to_bv 64 dl'); C8 s0; C8 ra] -> rw_cells psegsUS m dlc [C8 old] ->
    0 <= SP -> SP + 32 <= 2^47 -> 0 < dlc -> dlc + 8 <= 2^47 -> (SP + 32 <= dlc \/ dlc + 8 <= SP) ->
    (forall (m' : mem) (a1' : word), mem_inv psegsUS m' -> munch [(dlc, dlc + 8)] m m' -> wmono psegsUS m m' ->
       rw_cells psegsUS m' dlc [C8 (Z_to_bv 64 dl')] ->
       evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP + 32)) gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) s1 a0 a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_compress2 + 0x2c))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 old SP dlc dl' j0 MI FR DLC SP0 SPH D0 DH DSEP K.
    pose proof (munch_refl [(dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    do 6 zstep.
    exact (K _ _ MI MU WM DLC).
  Qed.

  Lemma cw_pro : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc dlen : Z),
    mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned sp <= 2^47 ->
    rw_cells psegsUS m dlc [C8 (Z_to_bv 64 dlen)] -> 0 < dlc -> dlc mod 8 = 0 -> dlc + 8 <= 2^47 ->
    (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) ->
    (forall (m1 : mem) (j0 : list byte),
       mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp + -32) ->
       rw_cells psegsUS m1 (bv_unsigned sp + -32) [CB 8 j0; C8 (Z_to_bv 64 dlen); C8 s0; C8 ra] ->
       rw_cells psegsUS m1 dlc [C8 (Z_to_bv 64 dlen)] ->
       munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_compress + 0x30))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                            (Z_to_bv 64 dlc) s1 a0 (Z_to_bv 64 (bv_unsigned sp + -24)) a2 a3 (Z_to_bv 64 (-1)) a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 AddrUS.f_compress2_z) fc None m1 (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dlc) a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrUS.f_compress) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc dlen
           MI ST LOSP SP16 SPH DLC D0 D8 DH DSEP K.
    pose proof (proj1 ST) as LO0.
    pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    carve_frame 32%nat ST.
    do 4 zstep. rewrite (ZcC2LoopU.bv_eqb_lit0 dlc) by lia.
    replace (dlc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
    do 3 zstep. rewrite (land7_mod8 dlc) by lia.
    replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true by reflexivity. cbv beta iota delta [negb].
     
    do 5 zstep.
    exact (K _ _ MI ST FR DLC MU WM).
  Qed.

  Lemma cw_epi : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra s0 old : word) (SP dlc dl' : Z) (j0 : list byte),
    mem_inv psegsUS m ->
    rw_cells psegsUS m SP [CB 8 j0; C8 (Z_to_bv 64 dl'); C8 s0; C8 ra] -> rw_cells psegsUS m dlc [C8 old] ->
    0 <= SP -> SP + 32 <= 2^47 -> 0 < dlc -> dlc + 8 <= 2^47 -> (SP + 32 <= dlc \/ dlc + 8 <= SP) ->
    (forall (m' : mem) (a1' : word), mem_inv psegsUS m' -> munch [(dlc, dlc + 8)] m m' -> wmono psegsUS m m' ->
       rw_cells psegsUS m' dlc [C8 (Z_to_bv 64 dl')] ->
       evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (SP + 32)) gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) s1 a0 a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrUS.f_compress + 0x30))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc ra' gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           ra s0 old SP dlc dl' j0 MI FR DLC SP0 SPH D0 DH DSEP K.
    pose proof (munch_refl [(dlc, dlc + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    do 6 zstep.
    exact (K _ _ MI MU WM DLC).
  Qed.
End Pro.

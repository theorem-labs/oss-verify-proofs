(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzSkW2U GzSkW4U GzSkW5U GzSkC3U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).

 
Lemma bnd_room : forall g, GzBoundS.gz_bndU g -> 0 <= gz_have g < 2^32 ->
  -2^63 < gz_pos g /\ 0 <= gz_skip g < 2^63 /\ gz_pos g + gz_skip g < 2^63.
Proof.
  intros g ((H1 & H2) & H3) H4. unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in H3. lia.
Qed.

 
Lemma pos0_s64 : forall g wh, SysState.s64 (GzSkC3U.seek_pos0 g wh) = GzSkC3U.seek_pos0 g wh.
Proof.
  intros g wh. apply GzSeekM.s64_id. unfold GzSkC3U.seek_pos0.
  destruct (wh =? SysState.SEEK_SET); [lia| apply GzSkW4U.s64_rng].
Qed.

Lemma pos0_gt : forall g wh, -2^63 < gz_pos g -> 0 <= gz_skip g < 2^63 -> gz_pos g + gz_skip g < 2^63 ->
  -2^63 < GzSkC3U.seek_pos0 g wh.
Proof.
  intros g wh H1 H2 H3. unfold GzSkC3U.seek_pos0.
  destruct (wh =? SysState.SEEK_SET); [lia|].
  destruct (gz_past g =? 0); rewrite GzSeekM.s64_id by lia; lia.
Qed.

Lemma seek_entry_to_ac : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (offset whence lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> GzSkC3U.seek_ok_checks g whence -> -2^63 <= offset < 2^63 ->
  -2^31 <= gz_past g < 2^31 -> -2^63 <= gz_pos g < 2^63 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p -> mem_inv psegsUS m ->
   
  (GzSkW4U.ovf_refuse (GzSkC3U.seek_pos0 g whence) offset (gz_pos g) = true ->
     forall (a1' a2' a5' a6' : word) (m' : mem),
       munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       stk psegsUS m' lo (bv_unsigned sp) ->
       rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1' a2' (Z_to_bv 64 (-1))
                  (Z_to_bv 64 (gz_mode g)) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
   
  (GzSkW4U.ovf_refuse (GzSkC3U.seek_pos0 g whence) offset (gz_pos g) = false ->
     forall (a2' a5' a6' : word) (m' : mem) (j : list byte),
       munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
       stk psegsUS m' lo (bv_unsigned sp + -32) ->
       rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0
                             (Z_to_bv 64 (SysState.s64 (GzSkC3U.seek_pos0 g whence + offset))) (Z_to_bv 64 p)
                             (Z_to_bv 64 (gz_pos g)) a2' (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g)) a5' a6' a7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrUS.f_gzseek64 + 248)) fc None m' (seg_rom psegsUS))) ->
   
  bv_unsigned sp mod 16 = 0 -> GzHandleSU.gz_ptrU p ->
  -2^63 < gz_pos g -> 0 <= gz_skip g < 2^63 -> gz_pos g + gz_skip g < 2^63 ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 offset) (Z_to_bv 64 whence) a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrUS.f_gzseek64) fc None m
                  (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH HCK Ho HPa Hxp Hc L1 L2 L3 L4 ST LO0 LOSP SPHI PSP MI HR HG SP16 HAL Hxl Hsk Hsum.
  destruct HCK as (Hm & He & Hw).
   
  eapply evt_cut;
    [ refine (GzSkW2U.seek_checks_ok ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 offset) (Z_to_bv 64 whence)
                a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0
                jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo (evt psegsUS P) Hp HPH Hm He Hc L1 L2 L3 L4 _
                ST LO0 LOSP SPHI SP16 PSP MI HAL)
    | intros ms' H'; exact H' ].
  intros a3' a5' a6' m' j E3 MU WM MI' ST' FR Hc'. subst a3'.
   
  eapply evt_cut;
    [ refine (GzSkW5U.seek_frame ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1))
                (Z_to_bv 64 (gz_mode g)) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g
                pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence (evt psegsUS P)
                Hp HPH Hw HPa Hc' L1 L2 L3 L4 _ _ Hxp Hsk Hsum)
    | intros ms' H'; exact H' ].
  -  
    intros EW a5''.
    assert (S0 : SysState.s64 0 = 0) by (apply GzSeekM.s64_id; lia).
    assert (EP : GzSkC3U.seek_pos0 g whence = 0) by (unfold GzSkC3U.seek_pos0; rewrite EW, Z.eqb_refl; reflexivity).
    rewrite EP in HR, HG.
    eapply evt_cut;
      [ refine (GzSkW4U.seek_ovf_b ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1))
                  (Z_to_bv 64 (gz_mode g)) a5'' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g
                  pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset 0 (evt psegsUS P)
                  Hp HPH Ho Hxp ltac:(rewrite S0; lia) ltac:(rewrite S0; intros; lia) Hc' L1 L2 L3 L4 _ _)
      | intros ms' H'; exact H' ].
    +  
      intros HRf s1' a1' a2' a5''' a6''. rewrite S0 in HRf.
      exact (GzSkW4U.seek_epi ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1' (Z_to_bv 64 p) a1' a2'
               (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g)) a5''' a6'' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m' sp lo j s1 s0 ra P FR ST' LO0 LOSP SPHI eq_refl
               (fun ST2 => HR HRf a1' a2' a5''' a6'' m' MU WM MI' ST2 Hc')).
    +  
      intros HGf a2' a5''' a6''. rewrite S0 in HGf |- *.
      exact (HG HGf a2' a5''' a6'' m' j MU WM MI' FR ST' Hc').
  -  
    intros EW X a3'' a5'' EX.
    assert (EP : GzSkC3U.seek_pos0 g whence = SysState.s64 X).
    { unfold GzSkC3U.seek_pos0. rewrite EW. change (SysState.SEEK_CUR =? SysState.SEEK_SET) with false.
      cbv iota. symmetry. exact EX. }
    assert (HX : -2^63 < SysState.s64 X).
    { rewrite EX. destruct (gz_past g =? 0); rewrite GzSeekM.s64_id by lia; lia. }
    rewrite EP in HR, HG.
    eapply evt_cut;
      [ refine (GzSkW4U.seek_ovf ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 a3''
                  (Z_to_bv 64 (gz_mode g)) a5'' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g
                  pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset X (evt psegsUS P)
                  Hp HPH Ho Hxp HX Hc' L1 L2 L3 L4 _ _)
      | intros ms' H'; exact H' ].
    +  
      intros HRf s1' a1' a2' a5''' a6''.
      exact (GzSkW4U.seek_epi ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1' (Z_to_bv 64 p) a1' a2'
               (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g)) a5''' a6'' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m' sp lo j s1 s0 ra P FR ST' LO0 LOSP SPHI eq_refl
               (fun ST2 => HR HRf a1' a2' a5''' a6'' m' MU WM MI' ST2 Hc')).
    +  
      intros HGf a2' a5''' a6''.
      exact (HG HGf a2' a5''' a6'' m' j MU WM MI' FR ST' Hc').
Qed.

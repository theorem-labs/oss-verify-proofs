(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP RMallocE SysZeroP RMalloc_ifaceP RDriver_ctx TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_tr_T P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S01_T.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_S01_T_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S01_TK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section FrTSK.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  #[local] Abbreviation mem := (word -> option byte).
  Lemma cb_sizeSK : forall n bs, Z.of_nat (cells_size [CB n bs]) = Z.of_nat n.
  Proof using. intros n bs. cbn [cells_size csize fold_right]. rewrite ?Nat.add_0_r. reflexivity. Qed.
  Lemma of_nat_40001SK : Z.of_nat 40001 = 40001. Proof using. vm_compute. reflexivity. Qed.
  Lemma astr_winSK : PLIB_W_LO <= S_SC_ASTR /\ S_SC_ASTR + 40001 <= PLIB_W_HI.
  Proof using. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
  Lemma astr_disjSK : forall a b, (Z.leb (S_SC_ASTR + 40001) a || Z.leb b S_SC_ASTR)%bool = true -> S_SC_ASTR + 40001 <= a \/ b <= S_SC_ASTR.
  Proof using. intros a b H. apply orb_true_iff in H. destruct H as [H|H]; apply Z.leb_le in H; lia. Qed.
  Lemma DEXTSK : (Z.leb (S_SC_ASTR + 40001) PAEF_EXT || Z.leb (PAEF_EXT + 4096) S_SC_ASTR)%bool = true. Proof using. vm_compute. reflexivity. Qed.
  Lemma DBLKSK : (Z.leb (S_SC_ASTR + 40001) PAEF_BLOCK || Z.leb (PAEF_BLOCK + 24) S_SC_ASTR)%bool = true. Proof using. vm_compute. reflexivity. Qed.
  Lemma DSTASK : (Z.leb (S_SC_ASTR + 40001) PDSL_STATICS || Z.leb (PDSL_STATICS + 88) S_SC_ASTR)%bool = true. Proof using. vm_compute. reflexivity. Qed.

  Lemma frag_T_keep_proofS : frag_T_keep_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd.
  Proof.
    unfold frag_T_keep_stmtS. intros until bitmap.
    intros HP INB BA FBC LC CAP L0 L6 EBM TRC SYZ AUX SAB AB47 ST CE LO ERR E0OK UR MEMI FRM SO TP SP16 A0 A1 A2 A3 EXK.
    cbv zeta. unfold S_TR_FRAME.

    pose proof ATOP_lo as AL. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5). cbn in R1, R2, R3, R4, R5.
    unfold PTARGET_RUN_STACK in LO.
    set (usp := bv_unsigned sp) in *.
    set (config := hdr_config L content). set (payload := hdr_payload L content). set (c0 := nth 0 config 0).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR. fold usp in SPR.
    assert (LEN : length (DrvAgree.zbytes content) = length content) by (unfold DrvAgree.zbytes; apply length_map).
    assert (CLEN : length config = Z.to_nat L) by (unfold config, hdr_config; rewrite length_firstn, length_skipn; unfold zlength in *; lia).
    assert (PLEN : zlength payload = zlength content - 6 - L) by (unfold payload, hdr_payload, zlength; rewrite length_skipn; unfold zlength in *; lia).
    assert (FBCF : Forall (fun b : Z => 0 <= b < 256) config) by (unfold config, hdr_config; apply Forall_firstn', Forall_skipn'; exact FBC).
    assert (FBP : Forall (fun b : Z => 0 <= b < 256) payload) by (unfold payload, hdr_payload; apply Forall_skipn'; exact FBC).
    assert (C0R : 0 <= c0 < 256).
    { unfold c0. destruct (le_lt_dec (length config) 0) as [LE|LT]; [rewrite nth_overflow by lia; lia| exact (proj1 (Forall_forall _ _) FBCF _ (nth_In _ _ LT))]. }

    assert (CFGB : bytes_at psegsS m (A + 2) (to_bytes config)).
    { unfold config, hdr_config. rewrite to_bytes_firstnS, to_bytes_skipnS, <- zbytes_to_bytesS. apply bytes_at_firstnS.
      replace (A + 2) with (A + Z.of_nat 2) by lia. apply bytes_at_skipnS; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    assert (PAYB : bytes_at psegsS m (A + 6 + L) (to_bytes payload)).
    { unfold payload, hdr_payload. rewrite to_bytes_skipnS, <- zbytes_to_bytesS.
      replace (A + 6 + L) with (A + Z.of_nat (Z.to_nat (6 + L))) by lia. apply bytes_at_skipnS; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    destruct TRC as (AEF0 & DSLC & UP & HC & _).
    destruct AEF0 as (AEFa & AEFb & (el & AEFc) & (ext & LEXT & AEFd)). destruct DSLC as (p1 & p2 & LP1 & LP2 & STC).
    subst a0 a1 a2 a3 tp. rewrite <- (MState.Z_to_bv_bv_unsigned sp). fold usp.
    unfold wz, PTARGET_RUN.

    eapply (tr_T0S _ usp lo (A + 2) L (A + 6 + L) (zlength content - 6 - L) (to_bytes config) m FR fc);
      [lia| lia| exact SP16| exact ST| lia| lia| unfold zlength in *; lia| lia| unfold zlength in *; lia| unfold zlength in *; lia
      | unfold u8ro; exact CFGB| rewrite to_bytes_length, CLEN; lia| left; unfold zlength in *; lia| exact MEMI|].
    intros m1 scr zs line vjunk y12 ZL SC BD LN VJ SV ST1 PB1 MU1 WM1 MI1.

    assert (T1f : forall A1 cs, rw_cells psegsS m A1 cs -> A1 + Z.of_nat (cells_size cs) <= usp - 1232 \/ usp <= A1 -> rw_cells psegsS m1 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; lia]. }
    assert (AEFc1 : rw_cells psegsS m1 (PAEF_BLOCK + 16) [C8 el]) by (apply (T1f _ _ AEFc); unfold PAEF_BLOCK; cbn; lia).
    assert (AEFd1 : rw_cells psegsS m1 PAEF_EXT [CB 4096 ext])
      by (apply (T1f _ _ AEFd);
          lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
            let s := eval lazy in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with s end;
          unfold PAEF_EXT; lia).

    assert (EXT : evt psegsS (fun ms2 => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : word -> option byte),
        ms2 = MS (mkR (Z_to_bv 64 S_T1_ENTRY) (Z_to_bv 64 (usp - 1232)) gp (Z_to_bv 64 RATP) t0' t1' t2'
                       (Z_to_bv 64 (t0_c0S L (to_bytes config))) s1 a0' a1' a2' a3' a4' a5' a6' a7'
                       (Z_to_bv 64 (Z.shiftr (t0_c0S L (to_bytes config)) 2)) s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 (A + 2)) s10 s11
                       t3' t4' t5' t6')
                 FR (Z_to_bv 64 S_T1_ENTRY) fc None m2 (seg_rom psegsS)
        /\ munch [(usp - 1232 - AEF_EXTEND_DEPTH, usp - 1232); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2
        /\ wmono psegsS m1 m2 /\ mem_inv psegsS m2 /\ stk psegsS m2 lo (usp - 1232)
        /\ rw_cells psegsS m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))]
        /\ (exists rest, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegsS m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]))
      (MS (mkR (Z_to_bv 64 S_T1_ENTRY) (Z_to_bv 64 (usp - 1232)) gp (Z_to_bv 64 RATP) t0 t1 t2
               (Z_to_bv 64 (t0_c0S L (to_bytes config))) s1
               (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 (zlength content - 6 - L)) a4 a5 a6 a7
               (Z_to_bv 64 (Z.shiftr (t0_c0S L (to_bytes config)) 2)) s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 (A + 2)) s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 S_AEF_EXTEND) fc None m1 (seg_rom psegsS))).
    { apply (frag_T_extS gp t0 t1 t2 s1 a4 a5 a6 a7 s3 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 y12 FR fc A L (zlength content - 6 - L) lo usp config el ext m1);
        [lia| unfold zlength in *; lia| lia| pose proof ATOP_lo; lia| lia| lia| lia
        | unfold PAEF_EXT; unfold zlength in *; lia| unfold zlength in *; lia
        | exact CLEN| exact LEXT| exact ST1| exact PB1| exact MI1| exact AEFc1| exact AEFd1]. }

    eapply evt_cut; [exact EXT|]. cbv beta. clear EXT.
    intros ms2 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & (rest & LR2 & EX2)).
    unfold AEF_EXTEND_DEPTH in MU2.
    assert (T2f : forall A1 cs, rw_cells psegsS m1 A1 cs ->
              disjoint_from [(usp - 1232 - 16, usp - 1232); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegsS m2 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU2| exact WM2| exact D]. }
    assert (EC0 : t0_c0S L (to_bytes config) = c0).
    { unfold t0_c0S, c0. destruct (Z.eqb_spec L 0) as [L00|L00].
      - rewrite nth_overflow by (rewrite CLEN; lia). reflexivity.
      - rewrite zbyte_at_to_bytes by (try exact FBCF; lia). unfold znth. cbn. reflexivity. }
    rewrite EC0.
    assert (ESEED : t0_seedS L (to_bytes config) = seed_ofS (nth 1 config 0)).
    { unfold t0_seedS, seed_ofS. destruct (Z.ltb_spec L 2) as [L2|L2].
      - rewrite nth_overflow by (rewrite CLEN; lia). rewrite Z.lxor_0_r. reflexivity.
      - rewrite zbyte_at_to_bytes by (try exact FBCF; lia). unfold znth. cbn [Z.ltb Z.to_nat Pos.to_nat].
        rewrite Z.lxor_comm. reflexivity. }
    assert (BD2 : rw_cells psegsS m2 (usp - 1232 + 72) (band_ofS (t0_bandS zs (A + 6 + L) (zlength content - 6 - L) (t0_seedS L (to_bytes config))))).
    { apply (T2f _ _ BD). unfold band_ofS. cbn. pose proof ATOP_lo as AL0. unfold PAEF_EXT, PAEF_BLOCK in *. lia. }
    assert (STC2 : rw_cells psegsS m2 PDSL_STATICS [C1 (Z_to_bv 8 1); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2; C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)]).
    { apply (T2f _ _ ltac:(apply (T1f _ _ STC); cbn; pose proof ATOP_lo; unfold PDSL_STATICS in *; lia)). cbn. unfold PAEF_EXT, PAEF_BLOCK, PDSL_STATICS. lia. }
    assert (UP2 : stdout_ptr_cells m2).
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in UP |- *. destruct UP as [Ua Ub].
      split; [apply (T2f _ _ ltac:(apply (T1f _ _ Ua); cbn; lia)); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia
             | apply (T2f _ _ ltac:(apply (T1f _ _ Ub); cbn; lia)); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia]. }
    eapply (tr_T1S _ (usp - 1232) c0 (A + 2) L _ 1 0 0 0 0 0 p1 p2 (repeat (Z_to_bv 8 0) 48) m2 FR fc);
      [lia| lia| clear - SP16; Z.div_mod_to_equations; lia| exact C0R| lia| lia| lia| lia| exact LP1| exact LP2| apply repeat_length| exact BD2
      | unfold statics_cells, wz; unfold wz in STC2; exact STC2| exact UP2| exact MI2|].
    intros m3 y5 y6 y7 y11 y12' y13' y14 y15 y16 y17 BD3 STC3 UP3 MU3 WM3 MI3. apply evt_done. unfold PDSL_STATICS in MU3, STC3.
    pose proof (frag_T_tailS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m st LB p A cap L content AB lo errv bitmap HP INB FBC LC CAP L0 L6 EBM AEFa AEFb p1 p2 LP1 LP2 HC SYZ AUX usp eq_refl SAB AB47 CE LO ERR UR FRM SO SP16 AL R1 R2 R3 R4 R5 config eq_refl payload eq_refl c0 eq_refl SPR LEN CLEN PLEN FBCF FBP C0R CFGB PAYB m1 scr zs line vjunk ZL SC LN VJ SV MU1 WM1 T1f u3 u4 u5 u6 m2 MU2 WM2 ST2 LC2 rest LR2 EX2 T2f EC0 ESEED m3 y5 y6 y7 y11 y12' y13' y14 y15 y16 y17 BD3 STC3 UP3 MU3 WM3 MI3) as TAIL.
    destruct TAIL as (x1 & x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x26 & x28 & x29 & x30 & x31 & FR' & fc' & m'
                      & s & EQ & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
    pose proof (f_equal ms_mem EQ) as EM. unfold MS in EM. cbn [ms_mem] in EM. subst m'.
    exists x1, x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x26, x28, x29, x30, x31, FR', fc', m3, s.
    refine (conj EQ (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj Q7 _)))))))).
    intros (sa & C & AOK). exists sa. split; [| exact AOK].
    pose proof astr_winSK as (AW1 & AW2).
    pose proof (astr_disjSK _ _ DEXTSK) as D1. pose proof (astr_disjSK _ _ DBLKSK) as D2.
    pose proof (astr_disjSK _ _ DSTASK) as D3.
    assert (SZ : Z.of_nat (cells_size [CB 40001 sa]) = 40001) by (rewrite cb_sizeSK; exact of_nat_40001SK).
    set (SA := S_SC_ASTR) in *. clearbody SA.
    eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact C| exact MU1| exact WM1| ]
      | exact MU2| exact WM2| ]| exact MU3| exact WM3| ];
      rewrite SZ; cbn; unfold PAEF_EXT, PAEF_BLOCK, PDSL_STATICS, PLIB_W_LO, PLIB_W_HI in *; lia.
  Qed.
End FrTSK.

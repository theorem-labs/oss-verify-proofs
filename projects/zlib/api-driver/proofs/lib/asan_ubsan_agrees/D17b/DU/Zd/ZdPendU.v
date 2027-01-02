(*              (Part D M4,           ): ZdStmtDU.deflatePending_stmtU for ZdRepU.srep_def = ZdRawU's two walks
   (accepted / rejected status) + srep_def's field facts + ZdModelU's model values. DS6u's cells read
   Segs6u.s6u_segs, which B3 stage 0 defines as DUImg.psegs. One fact that does not exist yet is a SECTION HYPOTHESIS,
   so that discharging it later changes no proof line:
   - CELL_RO8 / CELL_RO4: an E1 cell as a DU ro_cells fact (M4's Lib/CellBridge.v,             's). *)
(* r11 (E2a,           ): the theorems here are for ZdRepU.srep_def0, r10's exact form (renamed ..._stmtU0_...);
   ZdLiftU carries each to r11's twin srep_def. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.   (* M4: E1 cells <-> DU cell lists *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
Import ListNotations.
Open Scope Z_scope.

Lemma rw_cells_C4_bound : forall (m : word -> option byte) a v, rw_cells psegs m a [C4 v] -> 0 <= a /\ a + 4 <= 2^64.
Proof.
  intros m a v [[_ H] _]. pose proof (bytes_at_bound _ _ _ _ H) as B.
  cbn [cells_bytes cbytes] in B. rewrite app_nil_r, length_le4 in B. lia.
Qed.

Section Pend.
  Hypothesis CELL_RO8 : forall (m : word -> option byte) a v, MemRel.cell psegs m a 8 v -> 0 <= a -> a + 8 <= 2^64 ->
    ro_cells psegs m a [C8 (Z_to_bv 64 v)].
  Hypothesis CELL_RO4 : forall (m : word -> option byte) a v, MemRel.cell psegs m a 4 v -> 0 <= a -> a + 4 <= 2^64 ->
    ro_cells psegs m a [C4 (Z_to_bv 64 v)].

  Theorem deflatePending_stmtU0_ok : ZdStmtDU.deflatePending_stmtU srep_def0.
  Proof.
    unfold ZdStmtDU.deflatePending_stmtU, ZdStmtDU.U_DEFLATEPENDING, ZdStmtDU.ZD_STACK_U.
    intros d L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv pendc bitsc z ds jp jb SR MI ST LOSP SP16 RA2 FRM PC BC PC4 BC4 SPP SPB DPB DISJ.
    destruct SR as (S & p & gh & ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    unfold zsrep, zsrep_hz in ZS.
    destruct ZS as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    unfold dsk_ranges in RG.
    pose proof (proj1 ST) as LO0.
    pose proof (rw_cells_C4_bound _ _ _ PC) as PCR. pose proof (rw_cells_C4_bound _ _ _ BC) as BCR.
    (* r5: the two values fit their C types *)
    assert (PVR : 0 <= ds_pending ds < 2^32 /\ -2^31 <= ds_bi_valid ds < 2^31).
    { pose proof DIv as (_ & _ & BV & _ & PO & POP & _). pose proof DZ as (_ & HB & _ & _ & _ & _ & _ & LBS & _ & _ & _ & _ & _ & PBS).
      assert (L15 : 2 ^ (ds_hash_bits ds - 1) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
      clear - BV PO POP LBS PBS L15 RG. lia. }
    (* the state fields, as the walks' ro_cells *)
    pose proof (DSLayout.dsl_strm _ _ _ _ _ _ _ _ SC) as CSTRM.
    pose proof (DSLayout.dsl_status _ _ _ _ _ _ _ _ SC) as CST.
    pose proof (DSLayout.dsl_pending _ _ _ _ _ _ _ _ SC) as CPE.
    pose proof (DSLayout.dsl_bi_valid _ _ _ _ _ _ _ _ SC) as CBI.
    unfold Segs6u.s6u_segs in CSTRM, CST, CPE, CBI. rewrite PSTRM in CSTRM.
    cbn [ds_status ds_pending ds_bi_valid set_gzhead] in CST, CPE, CBI.
    apply CELL_RO8 in CSTRM; [|lia|lia]. apply CELL_RO4 in CST; [|lia|lia].
    apply CELL_RO8 in CPE; [|lia|lia]. apply CELL_RO4 in CBI; [|lia|lia].
    assert (ZAN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
    assert (ZFN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
    destruct (deflateStateCheck ds) eqn:CHK.
    - (* rejected: Z_STREAM_ERROR, nothing written *)
      rewrite (deflatePending14_m_bad ds CHK).
      assert (NOK : ~ dstatus_ok (ds_status ds)) by (intros H; apply deflateStateCheck_false in H; congruence).
      eapply evt_mono.
      + eapply (deflatePending_bad m F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pendc) (Z_to_bv 64 bitsc) a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv S (ds_status ds)).
        all: first [ exact (proj1 ZAL) | exact (proj1 ZFR) | exact (proj1 ZST) | eassumption | lia ].
      + intros ms' (t0' & t1' & t2' & a1 & a2 & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & E & FRM').
        exists t0', t1', t2', a1, a2, a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m.
        split; [exact E|]. unfold Z_STREAM_ERROR, Z_OK. cbn [Z.eqb Pos.eqb].
        repeat match goal with |- _ /\ _ => split end.
        all: first [ assumption | apply munch_refl | apply wmono_refl | lia ].
    - (* accepted: Z_OK, *pending = s->pending, *bits = s->bi_valid *)
      pose proof (proj1 (deflateStateCheck_false ds) CHK) as SOK.
      rewrite (deflatePending14_m_ok ds CHK (proj1 PVR)).
      (* zlib 1.4 (                 ): deflatePending stores *bits BEFORE it reads s->pending (1.3.1 stored *pending
         before it read s->bi_valid), so the output that must be apart from the state is *bits, and the field is
         pending (S + 40, 8 bytes): both outputs are outside the state's block *)
      assert (DB : bitsc + 4 <= S + 40 \/ S + 40 + 8 <= bitsc).
      { destruct (Z_lt_le_dec (bitsc + 3) (S + 40)) as [Hl|Hl]; [left; lia|].
        destruct (Z_lt_le_dec (S + 47) bitsc) as [Hr|Hr]; [right; lia|].
        exfalso. assert (IN : bitsc <= Z.max bitsc (S + 40) < bitsc + 4) by lia.
        destruct (DISJ _ (or_intror IN)) as [_ NB]. apply NB.
        destruct BLK as ((blk & LB & SA & SR') & _). unfold HookU.HOOK_HDR, DS6u.ds6u_SIZE in *.
        exists (ds_self_blk ds), blk. split; [unfold LibInvD.def_blks; left; reflexivity|]. split; [exact LB|]. lia. }
      eapply evt_mono.
      + eapply (deflatePending_raw m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  lo pv S pendc bitsc (ds_status ds) (ds_pending ds) (ds_bi_valid ds)).
        all: first [ exact (proj1 ZAL) | exact (proj1 ZFR) | exact (proj1 ZST) | eassumption | lia ].
      + intros ms' (t0' & t1' & t2' & a1 & a2 & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & E & FRM'
                    & MU & WM & MI' & ST' & PC' & BC').
        exists t0', t1', t2', a1, a2, a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
        split; [exact E|]. unfold Z_OK, Z_STREAM_ERROR. cbn [Z.eqb].   (* 1.4 cells form: 0 =? -2 is false *)
        repeat match goal with |- _ /\ _ => split end.
        all: try (eapply munch_weaken; [|exact MU]; intros x (H1 & H2 & H3 & _); cbn; tauto).
        all: first [ assumption | lia ].
  Qed.
End Pend.

(** with M4's bridge (Lib/CellBridge.v,       ): the statement itself *)
Theorem deflatePending_stmtU0_holds : ZdStmtDU.deflatePending_stmtU srep_def0.
Proof. exact (deflatePending_stmtU0_ok (CellBridge.cell_ro_cells_C8 psegs) (CellBridge.cell_ro_cells_C4 psegs)). Qed.

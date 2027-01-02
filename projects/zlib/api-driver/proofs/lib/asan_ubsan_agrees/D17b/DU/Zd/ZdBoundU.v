(*              (Part D M4,           ): ZdStmtDU.deflateBound_stmtU for ZdRepU.srep_def = ZdRawU's two walks
   (accepted / rejected status) + srep_def's field facts + ZdModelU's model values. As in ZdPendU, the
   cell -> ro_cells bridge (M4) is a section hypothesis. What deflateBound needs of trep (M2's header representation)
   is ONE hypothesis, TREP_GZ; r2 restates it as ZtRepU.TREP_GZ_r2 (                   ), whose two NUL premises come
   from deflateBound_stmtU r4's header premise. *)
(* r11 (E2a,           ): the theorems here are for ZdRepU.srep_def0, r10's exact form (renamed ..._stmtU0_...);
   ZdLiftU carries each to r11's twin srep_def. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.   (* M4: E1 cells <-> DU cell lists *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
Import ListNotations.
Open Scope Z_scope.

Section Bound.
  Hypothesis CELL_RO8 : forall (m : word -> option byte) a v, MemRel.cell psegs m a 8 v -> 0 <= a -> a + 8 <= 2^64 ->
    ro_cells psegs m a [C8 (Z_to_bv 64 v)].
  Hypothesis CELL_RO4 : forall (m : word -> option byte) a v, MemRel.cell psegs m a 4 v -> 0 <= a -> a + 4 <= 2^64 ->
    ro_cells psegs m a [C4 (Z_to_bv 64 v)].

  Variable trep : (word -> option byte) -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  (** what deflateBound needs of trep: the struct a nonzero header id is filed under has the cells deflateBound reads
      (ZdRawU.gz_hdr_cells), and their four contributions to the bound are the model header's
      (the premise of ZdModelU.deflateBound_gm_eq). r2: ZtRepU.TREP_GZ_r2's shape (positive id, NUL-terminated name /
      comment) *)
  Hypothesis TREP_GZ : forall m t LA HA id a, trep m t LA HA -> 0 < id -> HA id = Some a ->
    (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) id) = Some l -> In 0 l) ->
    (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) id) = Some l -> In 0 l) ->
    exists ex xl nm cm hc nbs cbs, gz_hdr_cells m a ex xl nm nbs cm cbs hc
      /\ (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) id) with
          | Some _ => wrap32 (2 + wrap32 (gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) id))) | None => 0 end)
         = (if ex =? 0 then 0 else (xl + 2) mod 2^32)
      /\ gz_strlen1 (gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) id)) = gz_strl nm nbs
      /\ gz_strlen1 (gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) id)) = gz_strl cm cbs
      /\ (if negb (gzh_hcrc (DslZlib.hd_lookup (DslZlib.zt_heads t) id) =? 0) then 2 else 0) = (if hc =? 0 then 0 else 2).

  Theorem deflateBound_stmtU0_ok : ZdStmtDU.deflateBound_stmtU srep_def0 trep.
  Proof.
    unfold ZdStmtDU.deflateBound_stmtU, ZdStmtDU.U_DEFLATEBOUND, ZdStmtDU.ZD_STACK_U.
    intros d L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv slen z ds SR TR NUL MI ST LOSP SP16 RA2 FRM SL.
    destruct SR as (S & p & gh & ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    unfold zsrep, zsrep_hz in ZS.
    destruct ZS as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    unfold dsk_ranges in RG.
    pose proof (proj1 ST) as LO0.
    assert (GHR : 0 <= gh < 2^64 /\ ((ds_gzhead ds =? 0) = (gh =? 0))).
    { unfold gzh_addr in GZ. destruct (Z.eqb_spec (ds_gzhead ds) 0) as [G0|G0].
      - subst gh. split; [lia| reflexivity].
      - destruct GZ as (_ & _ & GR). split; [lia|]. symmetry. apply Z.eqb_neq. lia. }
    (* the state fields, as the walks' ro_cells *)
    pose proof (DSLayout.dsl_strm _ _ _ _ _ _ _ _ SC) as CSTRM.
    pose proof (DSLayout.dsl_status _ _ _ _ _ _ _ _ SC) as CST.
    pose proof (DSLayout.dsl_wrap _ _ _ _ _ _ _ _ SC) as CWR.
    pose proof (DSLayout.dsl_strstart _ _ _ _ _ _ _ _ SC) as CSS.
    pose proof (DSLayout.dsl_w_bits _ _ _ _ _ _ _ _ SC) as CWB.
    pose proof (DSLayout.dsl_level _ _ _ _ _ _ _ _ SC) as CLV.
    pose proof (MemRel.fields_nth _ _ _ _ _ 7 56 8%nat _ SC eq_refl eq_refl) as CGZ.
    pose proof (MemRel.fields_nth _ _ _ _ _ 20 136 4%nat _ SC eq_refl eq_refl) as CHB.
    unfold Segs6u.s6u_segs in CSTRM, CST, CWR, CSS, CWB, CLV, CGZ, CHB. rewrite PSTRM in CSTRM.
    cbn [ds_status ds_wrap ds_strstart ds_w_bits ds_level ds_gzhead ds_hash_bits set_gzhead] in CST, CWR, CSS, CWB, CLV, CGZ, CHB.
    apply CELL_RO8 in CSTRM; [|lia|lia]. apply CELL_RO4 in CST; [|lia|lia].
    apply CELL_RO4 in CWR; [|lia|lia]. apply CELL_RO4 in CSS; [|lia|lia].
    apply CELL_RO4 in CWB; [|lia|lia]. apply CELL_RO4 in CLV; [|lia|lia].
    apply CELL_RO8 in CGZ; [|lia|lia]. apply CELL_RO4 in CHB; [|lia|lia].
    assert (ZAN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
    assert (ZFN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
    destruct (deflateStateCheck ds) eqn:CHK.
    - (* rejected: the larger conservative bound + 6 *)
      rewrite (deflateBound_gm_bad _ ds slen CHK ltac:(lia)).
      assert (NOK : ~ dstatus_ok (ds_status ds)) by (intros H; apply deflateStateCheck_false in H; congruence).
      eapply evt_mono.
      + eapply (deflateBound_bad m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv S slen (ds_status ds)).
        all: first [ exact (proj1 ZAL) | exact (proj1 ZFR) | exact (proj1 ZST) | eassumption | lia ].
      + intros ms' (t0' & t1' & t2' & a1 & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & E & FRM'
                    & MU & WM & MI' & ST').
        exists t0', t1', t2', a1, a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
        split; [exact E|]. repeat match goal with |- _ /\ _ => split end; try assumption.
        all: unfold dbound_bad; apply Z.mod_pos_bound; lia.
    - (* accepted: ZdRawU.dbound_res with the wrapper length, the header's contributions from trep *)
      pose proof (proj1 (deflateStateCheck_false ds) CHK) as SOK.
      assert (HDR : exists ex xl nm cm hc nbs cbs,
                 (Z.abs (ds_wrap ds) = 2 -> gh <> 0 -> gz_hdr_cells m gh ex xl nm nbs cm cbs hc)
                 /\ (Z.abs (ds_wrap ds) = 2 -> ds_gzhead ds <> 0 ->
                     (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) with
                      | Some _ => wrap32 (2 + wrap32 (gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))))
                      | None => 0 end) = (if ex =? 0 then 0 else (xl + 2) mod 2^32)
                     /\ gz_strlen1 (gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))) = gz_strl nm nbs
                     /\ gz_strlen1 (gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))) = gz_strl cm cbs
                     /\ (if negb (gzh_hcrc (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) =? 0) then 2 else 0)
                        = (if hc =? 0 then 0 else 2))).
      { unfold gzh_addr in GZ. destruct (Z.eqb_spec (ds_gzhead ds) 0) as [G0|G0].
        - exists 0, 0, 0, 0, 0, [], []. split; intros W G; [subst gh; congruence| congruence].
        - destruct GZ as (IDp & HAg & _). destruct (NUL G0) as (NN & NC).
          destruct (TREP_GZ m t LA HA (ds_gzhead ds) gh TR IDp HAg NN NC) as (ex & xl & nm & cm & hc & nbs & cbs & HC & E1).
          exists ex, xl, nm, cm, hc, nbs, cbs. split; intros; [exact HC| exact E1]. }
      destruct HDR as (ex & xl & nm & cm & hc & nbs & cbs & HC & HE).
      (* zlib 1.4 (                 ): the walk needs wrap <> INT_MIN (UBSan's negation check in |wrap|): dsk_inv;
         the model's saturating sums need the wrapper length bounded: the header cells' ranges *)
      pose proof (proj1 DIv) as WRI.
      assert (DW : 0 <= dwrap (ds_wrap ds) (ds_strstart ds) (ds_gzhead ds) ex xl nm nbs cm cbs hc < 2^33).
      { unfold dwrap, dwrap_nohdr. rewrite (proj2 GHR).
        destruct (Z.eqb_spec (Z.abs (ds_wrap ds)) 2) as [W2|W2]; destruct (Z.eqb_spec gh 0) as [G0|G0]; cbn [andb negb].
        (*             speed (    ): each case's lia sees only its facts (z14: 9.4 s u over the whole context); goals 1, 3, 4
           are closed conditionals over ds_wrap / ds_strstart, goal 2 is the header's length *)
        all: unfold dwrap_hdr, gz_strl.
        2: { destruct (HC W2 G0) as (_ & _ & _ & _ & _ & _ & XLR & _ & _ & _ & _ & _ & _ & _ & _ & LEN).
             pose proof (Z.mod_pos_bound (xl + 2) (2^32) ltac:(lia)) as XM. clear - XLR LEN XM.
             repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. }
        all: clear - ds; repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. }
      rewrite (deflateBound_gm_eq _ ds slen ex xl nm cm hc nbs cbs CHK SL DW HE).
      replace (dwrap (ds_wrap ds) (ds_strstart ds) (ds_gzhead ds) ex xl nm nbs cm cbs hc)
        with (dwrap (ds_wrap ds) (ds_strstart ds) gh ex xl nm nbs cm cbs hc) by (unfold dwrap; rewrite (proj2 GHR); reflexivity).
      eapply evt_mono.
      + eapply (deflateBound_raw m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  lo pv S slen (ds_status ds) (ds_wrap ds) (ds_strstart ds) gh ex xl nm cm hc
                  (ds_w_bits ds) (ds_hash_bits ds) (ds_level ds) nbs cbs).
        all: first [ exact (proj1 ZAL) | exact (proj1 ZFR) | exact (proj1 ZST) | eassumption | lia ].
      + intros ms' (t0' & t1' & t2' & a1 & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & E & FRM'
                    & MU & WM & MI' & ST').
        exists t0', t1', t2', a1, a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
        split; [exact E|]. repeat match goal with |- _ /\ _ => split end; try assumption.
        all: unfold dbound_res; destruct (_ && _)%bool; apply Z.mod_pos_bound; lia.
  Qed.
End Bound.

(** with M4's bridge (Lib/CellBridge.v,       ): the statement for every trep that gives TREP_GZ's header facts; the
    premise is ZtRepU.TREP_GZ_r2 verbatim, for any trep *)
Theorem deflateBound_stmtU0_holds : forall trep : (word -> option byte) -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop,
  (forall m t LA HA id a, trep m t LA HA -> 0 < id -> HA id = Some a ->
    (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) id) = Some l -> In 0 l) ->
    (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) id) = Some l -> In 0 l) ->
    exists ex xl nm cm hc nbs cbs, gz_hdr_cells m a ex xl nm nbs cm cbs hc
      /\ (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) id) with
          | Some _ => wrap32 (2 + wrap32 (gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) id))) | None => 0 end)
         = (if ex =? 0 then 0 else (xl + 2) mod 2^32)
      /\ gz_strlen1 (gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) id)) = gz_strl nm nbs
      /\ gz_strlen1 (gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) id)) = gz_strl cm cbs
      /\ (if negb (gzh_hcrc (DslZlib.hd_lookup (DslZlib.zt_heads t) id) =? 0) then 2 else 0) = (if hc =? 0 then 0 else 2)) ->
  ZdStmtDU.deflateBound_stmtU srep_def0 trep.
Proof. exact (deflateBound_stmtU0_ok (CellBridge.cell_ro_cells_C8 psegs) (CellBridge.cell_ro_cells_C4 psegs)). Qed.

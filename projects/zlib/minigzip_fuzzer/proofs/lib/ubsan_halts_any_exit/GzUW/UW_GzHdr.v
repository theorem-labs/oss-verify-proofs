
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_GzHdr — deflate()'s GZIP_STATE arm on gzio_fuzzer's UBSan image (gzhead = Z_NULL) (U-B2 row 13;
    t1-uncompress)

    The plain lineage's GzW/DeflGzHdr on the U kit (learnings-courier's s3-free [deflR]).  From the status dispatch's
    GZIP_STATE test at 0x1fae4 (a0 = strm, a3 = status 57): s3 = strm, strm->adler = crc32(0, Z_NULL, 0) (GzUW/UCrc_kit's
    [crc32_null_stmtU], a section hypothesis), the ten header bytes 1f 8b 08 00 00 00 00 00 xfl 03, status =
    BUSY_STATE, flush_pending, and then either the early return (pending <> 0, [Z_DEFL_LF]) or the blocks (0x206dc), as
    Deflate.deflate_gzip_header says.  Each put_byte carries UBSan's checks on pending_buf + pending (trap 0x20ad0;
    the first one's branches go to the store, the later ones' to the trap).  The shape follows U/Zg_defl_hdr's
    zlib-header arm ([defl_hdrg] / [hdr_tailg]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_defl_model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model
  Z_slow_kit Z_defl_kit Z_defl_arms Z_putmsb Z_flushpend Z_ukit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel
  FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UCrc_kit UW_GzHdrModel UW_DA_BdTail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The machine arm                                                           *)
(* ------------------------------------------------------------------------- *)

Definition Z_DEFL_GZT : Z := (symaddr (Symbols.Ubsan.s_deflate + 0x260)%Z).

(** deflate at the status dispatch's GZIP_STATE test (0x1fae4), reached from [Z_DEFL_DISP] (status not 42 / 666):
    a0 = strm, a1 = flush, a3 = status.  The body is learnings-courier's UW_DeflDisp3.DKG (the two unfold to the
    same term). *)
Definition DKGU (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt usegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) y12 (wz (ds_status X)) y14 y15 y16 y17
                       y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate + 0x260)%Z)) fc None m' (seg_rom usegs)).

(** the machine's XFL computation at level <> 9: ((level < 2) | (strategy >= 2)) << 2 *)
Lemma xfl_byte_ne9 : forall X, 0 <= ds_level X <= 9 -> ds_level X <> 9 -> 0 <= ds_strategy X <= 4 ->
  bv_unsigned (wz (Z.shiftl (Z.lor (Z.b2z (Z.lxor (ds_level X) 9223372036854775808 <? 9223372036854775810))
                               (Z.lxor (Z.b2z (Z.lxor (ds_strategy X) 9223372036854775808 <? 9223372036854775810)) 1))
                       2)) mod 2^8
  = wrap8 (gz_xfl X) mod 2^8.
Proof.
  intros X HL HN HS. unfold gz_xfl.
  remember (ds_level X) as lv eqn:Elv. remember (ds_strategy X) as st eqn:Est. clear Elv Est X.
  assert (Cl : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8) by lia.
  assert (Cs : st = 0 \/ st = 1 \/ st = 2 \/ st = 3 \/ st = 4) by lia.
  destruct Cl as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]];
    destruct Cs as [->|[->|[->|[->| ->]]]]; vm_compute; reflexivity.
Qed.

Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.
(** one put_byte's UBSan checks after pending's load / increment (ld, ld, add, add, sd): the overflow test, the
    null-xor test, the null test, all to the trap *)
Ltac pb_chk := zs; zs; zstep; zstep; zs; gF; zstep; zstep; zstep; gX; gF.

Section GZHDR.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
  (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HCRC0 : crc32_null_stmtU.

Lemma defl_gzhdrU : forall (Q : machine_state -> Prop) (X : deflate_state),
  ds_status X = 57 -> ds_gzhead X = 0 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  0 <= ds_pending X -> ds_pending X + 10 <= 65536 -> ds_lit_bufsize X = 16384 ->
  0 <= cs_avail_out (ds_strm X) < 2^31 ->
  fp_ok (gzhdr_st X) -> ds_status (flush_pending (gzhdr_st X)) = 113 -> 0 <= ds_pending (flush_pending (gzhdr_st X)) < 2^64 ->
  Box (length (cs_out_rev (ds_strm (flush_pending (gzhdr_st X)))) <= length rest0)%nat ->
  (ds_pending (flush_pending (gzhdr_st X)) <> 0 -> DKL3 L flush rest0 lo r F fc me (wz (dl_S L)) Q (flush_pending (gzhdr_st X))) ->
  (ds_pending (flush_pending (gzhdr_st X)) = 0 -> DK3 L flush rest0 lo r F fc me (wz (dl_S L)) Q (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z) (flush_pending (gzhdr_st X))) ->
  DKGU L flush rest0 lo r F fc me Q X.
Proof using HCRC0 HTFB CTX inp.
  intros Q X EST GZH LV SG RP0 RP10 LBS RAO FPOK STF RPF ROOMF KL K90.
  unfold DKGU. intros until m'. intros (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_zs ZS. open_A GA. rewrite GZH in GA. open_pend Gpend. pose proof (ln_pend _ LENS) as Lpend.
  pose proof (lo_b _ LAY) as BKb. unfold blk_ok in BKb.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  rewrite EST.
  (* status = 57 *)
  zs. zstep. closed_br.
  (* s3 = strm; crc32(0L, Z_NULL, 0) *)
  zs. zs. zs. zs. zstep.
  (* the arm's footprint: the callee's stack, the stream, the state's head and the pending buffer *)
  remember (wz (bv_unsigned (r_sp r) + -64)) as spw eqn:Espw.
  pose proof (munch_refl [(lo, bv_unsigned spw); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212);
                          (dl_Ab L, dl_Ab L + 65536)] m') as MUf.
  pose proof (wmono_refl usegs m') as WMf.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply (HCRC0 0 0 lo); try eassumption; try (subst spw; rewrite ESP); try eassumption;
                     try (unfold CRCU_FRAME; lia); try lia | post_call segs mm] end.
  subst spw. rewrite ?ESP in *.
  (* strm->adler = 0; the byte 31 (this put_byte's checks branch to the store) *)
  zs. zs. zs. zstep. zstep. zs. gT. zstep. zstep. zstep. gX. gF. zstep.
  pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 31) ltac:(vm_compute; reflexivity).
  (* 139, 8 *)
  pb_chk. zstep. pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 139) ltac:(vm_compute; reflexivity).
  pb_chk. zstep. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 8) ltac:(vm_compute; reflexivity).
  (* gzhead == Z_NULL: four zero MTIME bytes and a zero FLG byte, then XFL and OS *)
  zs. zstep. closed_br.
  pb_chk. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  pb_chk. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  pb_chk. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  pb_chk. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  pb_chk. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zs. zs. zstep.
  if_cases KL9; zify_cond KL9; rewrite ?unsigned_lit in KL9 by lia; [do 6 zs| do 2 zs].
  all: pb_chk.
  1: pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (gz_xfl X)) ltac:(exact (xfl_byte_ne9 X LV KL9 SG)).
  2: pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (gz_xfl X))
       ltac:(unfold gz_xfl; rewrite KL9; vm_compute; reflexivity).
  all: pb_chk; zstep.
  all: pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 OS_CODE) ltac:(vm_compute; reflexivity).
  (* status = BUSY_STATE; flush_pending(strm) *)
  all: zs; zs; zs; zs.
  all: name_mem mC.
  all: tr_groups MUf WMf.
  all: assert (DRH : DREP mC L (gzhdr_st X))
         by (split;
             [ unfold gzhdr_st, crc32_init; dsred; do 4 eexists; unfold zs_call_cells, zs_priv_cells; cbn [app]; dsred;
               close_cells ZS
             | unfold gzhdr_st;
               constructor; [do 5 eexists; unfold dsA_cells, BUSY_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD
                            | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev
                            | exact Ghead| unfold dpend; dsred; exact Gpend| unfold gzhdr_pb; close_lens_set LENS| exact LAY1] ]).
  all: assert (DOH : dout mC L rest0 (ds_strm (gzhdr_st X)))
         by (unfold gzhdr_st; dsred; apply (dout_munch _ m' mC L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
  all: clear ZS GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
  all: call (flush_pending_spec HTFB L (gzhdr_st X) rest0 (zlength inp) lo);
         [ exact DRH| exact DOH| eassumption| rewrite ESP; eassumption| rewrite ESP; lia
         | rewrite ESP; unfold dlay_below; repeat split; first [lia | assumption | (hnf; hnf in BS; lia) | (hnf; hnf in BNI; lia)]
         | exact IO| exact FPOK| unfold gzhdr_st; dsred; rewrite LBS; reflexivity| unfold gzhdr_st; dsred; exact RAO
         | exact (unbox _ ROOMF)| reflexivity | idtac ].
  (* flush_pending's post at the return's memory, named (by the goal's memory: the two level branches each have
     their own) *)
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
         lazymatch goal with H : stk usegs mm _ _ |- _ => rewrite ?ESP in H; rename H into STKF end;
         lazymatch goal with H : DREP mm L _ |- _ => rename H into DRF end;
         lazymatch goal with H : dout mm L _ _ |- _ => rename H into DOF end;
         lazymatch goal with H : mem_inv usegs mm |- _ => rename H into MIF end;
         assert (DIF : DINV L rest0 lo r me (flush_pending (gzhdr_st X)) mm)
           by (split; [exact DRF|]; split; [exact DOF|]; split; [exact ROOMF|]; split; [eexists; exact FR|]; split; [exact STKF|];
               split; [exact MU|]; split; [exact WM| exact MIF])
       end.
  all: destruct DRF as [_ STF']; destruct STF' as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]; open_A GA.
  all: assert (RSTF : - 2^31 <= ds_status (flush_pending (gzhdr_st X)) < 2^31) by lia.
  all: zs. all: zstep. all: if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
  (* pending <> 0: return Z_OK with last_flush = -1 *)
  1,3: unfold DKL3, DK3, Z_DEFL_LF, deflR3 in KL; eapply (KL ltac:(lia)); exact DIF.
  (* pending = 0: status 113 falls through the NAME / HCRC tests to the blocks *)
  all: zs; rewrite STF; zs; zstep; closed_br; zs; zstep; closed_br; zs; zstep; closed_br; zstep.
  all: unfold DK3, deflR3 in K90; eapply (K90 ltac:(lia)); exact DIF.
Qed.
End GZHDR.

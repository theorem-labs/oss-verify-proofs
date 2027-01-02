(*         (Part D,           ): THE K_INF SERIALIZER'S READ LAW (team            , item (a);        's                    ):
   the inflate_state fields dsl_serialize's K_INF branch reads itself (dsl.c 1842-1880: 15 scalars and the head pointer), as
   read-only cells at the state struct holding the G0 MODEL's values (not the twin's: srep_inf holds a twin s' with
   InflateIeq.SEQ s s', whose icoreq part keeps every one of these fields), in ZdReadU.SREP_DEF_P13's shape, over any srep_inf
   (LibRepU's Variable); the z_stream part is ZRepU.zsrep (one S for both). inflateMark / inflateCodesUsed /
   inflateSyncPoint / inflateGetDictionary are library CALLS (their statements), not reads.
   Which ranges: DslZlib.ser_inf writes ser_u32 / ser_u64 as the value's low bytes and ser_i64 as its value mod 2^64, so the
   unsigned fields need none and the seven int fields widened to int64 (lw sign-extends) need the model's value to be an int:
   [ser_inf_ranges].
   Owner of srep_inf (fit check): pc-inflate. Proof (       , follows): ZiRepU.srep_inf_at's IS6.is6_scalars (J6S ISLayout,
   MemRel.fields_nth) through               , the twin's values carried by SEQ's icoreq, the ranges from isk_ranges.
   r2: PROVED (srep_inf_ser_ok), statement text unchanged.
   r3 (       's asks        /       , its K_INF walk is the only consumer): ser_inf_ranges' mode conjunct is
   `0 <= is_mode s < 2^31` (dsl_serialize widens the unsigned inflate_mode, so the high word is 0); and the law says the
   state struct lies in the stream's own blocks (isk_blocks' self-block grant), so a walk can keep its cells across a
   call that writes the stack. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SREPI := (mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop).

(** the cells: the state struct at [S], the head pointer [h] (ZRepU.gzh_addr's address of the model's header id) *)
Definition ser_inf_cells (m : mem) (S h : Z) (s : inflate_state) : Prop :=
  ro_cells psegs m (S + AddrU.o_inflate_state__total) [C8 (Z_to_bv 64 (is_total s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__mode) [C4 (Z_to_bv 64 (is_mode s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__last) [C4 (Z_to_bv 64 (is_last s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__wrap) [C4 (Z_to_bv 64 (is_wrap s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__havedict) [C4 (Z_to_bv 64 (is_havedict s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__flags) [C4 (Z_to_bv 64 (is_flags s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__dmax) [C4 (Z_to_bv 64 (is_dmax s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__hold) [C8 (Z_to_bv 64 (is_hold s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__bits) [C4 (Z_to_bv 64 (is_bits s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__sane) [C4 (Z_to_bv 64 (is_sane s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__back) [C4 (Z_to_bv 64 (is_back s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__wbits) [C4 (Z_to_bv 64 (is_wbits s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__wsize) [C4 (Z_to_bv 64 (is_wsize s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__whave) [C4 (Z_to_bv 64 (is_whave s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__wnext) [C4 (Z_to_bv 64 (is_wnext s))]
  /\ ro_cells psegs m (S + AddrU.o_inflate_state__head) [C8 (Z_to_bv 64 h)].

(** the ranges the K_INF branch needs: the seven int fields it widens to int64 *)
Definition ser_inf_ranges (s : inflate_state) : Prop :=
  0 <= is_mode s < 2^31 /\ -2^31 <= is_last s < 2^31 /\ -2^31 <= is_wrap s < 2^31 /\ -2^31 <= is_havedict s < 2^31
  /\ -2^31 <= is_flags s < 2^31 /\ -2^31 <= is_sane s < 2^31 /\ -2^31 <= is_back s < 2^31.

(** THE LAW (item (a), inflate): one state struct S for the z_stream (its state pointer) and the fields *)
Definition SREP_INF_SER (srep_inf : SREPI) : Prop :=
  forall (m : mem) L HA pv z s, srep_inf m L HA pv z s ->
    exists S h, zsrep m pv S z /\ S mod 8 = 0 /\ S + 2^13 <= 2^64 /\ gzh_addr HA (is_head s) h
      /\ ser_inf_cells m S h s /\ ser_inf_ranges s
      /\ (forall a, S <= a < S + ISLayout.isl_SIZE -> LibRepP.fp_blks L (LibInvD.inf_blks s) a).

(* ===================================================================== *)
(** ** the proof for ZiRepU's srep_inf                                    *)
(* ===================================================================== *)
Theorem srep_inf_ser_ok : SREP_INF_SER srep_inf.
Proof.
  intros m L HA pv z s (s' & (SQ & _) & S & W & h & ZS & GZ & SC & AR & WIN & RG & BL & WR & AP & IV).
  destruct SQ as (IC & _). unfold InflateIeq.icoreq in IC.
  injection IC as E_mode E_last E_wrap E_havedict E_flags E_dmax E_total E_head E_wbits E_wsize E_whave E_wnext E_wblk
                  E_hold E_bits E_lencode E_distcode E_next E_sane E_back E_self.
  pose proof IV as (S8 & SH & SH47 & _).
  (* isk_ranges: mode, last, wrap, havedict, flags, then 21 more (dmax .. next), then sane, back, was and the arrays *)
  pose proof RG as (R_mode & R_last & R_wrap & R_havedict & R_flags
                    & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & R_sane & R_back & _).
  unfold IS6.is6_scalars in SC.
  (* each field's cell at the twin, then at the model state *)
  (* zlib 1.4 (                 ): the 1.4 offsets of J6S/ISLayout.isl_layout (the row numbers are the same) *)
  pose proof (MemRel.fields_nth _ _ _ _ _ 8 48 8%nat _ SC eq_refl eq_refl) as C_total.
  pose proof (MemRel.fields_nth _ _ _ _ _ 1 8 4%nat _ SC eq_refl eq_refl) as C_mode.
  pose proof (MemRel.fields_nth _ _ _ _ _ 2 12 4%nat _ SC eq_refl eq_refl) as C_last.
  pose proof (MemRel.fields_nth _ _ _ _ _ 3 16 4%nat _ SC eq_refl eq_refl) as C_wrap.
  pose proof (MemRel.fields_nth _ _ _ _ _ 4 24 4%nat _ SC eq_refl eq_refl) as C_havedict.
  pose proof (MemRel.fields_nth _ _ _ _ _ 5 28 4%nat _ SC eq_refl eq_refl) as C_flags.
  pose proof (MemRel.fields_nth _ _ _ _ _ 6 32 4%nat _ SC eq_refl eq_refl) as C_dmax.
  pose proof (MemRel.fields_nth _ _ _ _ _ 9 56 8%nat _ SC eq_refl eq_refl) as C_head.
  pose proof (MemRel.fields_nth _ _ _ _ _ 10 68 4%nat _ SC eq_refl eq_refl) as C_wbits.
  pose proof (MemRel.fields_nth _ _ _ _ _ 11 72 4%nat _ SC eq_refl eq_refl) as C_wsize.
  pose proof (MemRel.fields_nth _ _ _ _ _ 12 76 4%nat _ SC eq_refl eq_refl) as C_whave.
  pose proof (MemRel.fields_nth _ _ _ _ _ 13 80 4%nat _ SC eq_refl eq_refl) as C_wnext.
  pose proof (MemRel.fields_nth _ _ _ _ _ 15 96 8%nat _ SC eq_refl eq_refl) as C_hold.
  pose proof (MemRel.fields_nth _ _ _ _ _ 16 104 4%nat _ SC eq_refl eq_refl) as C_bits.
  pose proof (MemRel.fields_nth _ _ _ _ _ 29 7160 4%nat _ SC eq_refl eq_refl) as C_sane.
  pose proof (MemRel.fields_nth _ _ _ _ _ 30 7164 4%nat _ SC eq_refl eq_refl) as C_back.
  unfold Segs6u.s6u_segs in C_total, C_mode, C_last, C_wrap, C_havedict, C_flags, C_dmax, C_head, C_wbits, C_wsize, C_whave, C_wnext,
    C_hold, C_bits, C_sane, C_back.
  cbn [iset_head is_total is_mode is_last is_wrap is_havedict is_flags is_dmax is_head is_wbits is_wsize is_whave is_wnext is_hold
       is_bits is_sane is_back] in C_total, C_mode, C_last, C_wrap, C_havedict, C_flags, C_dmax, C_head, C_wbits, C_wsize, C_whave,
    C_wnext, C_hold, C_bits, C_sane, C_back.
  rewrite E_total in C_total. rewrite E_mode in C_mode. rewrite E_last in C_last. rewrite E_wrap in C_wrap.
  rewrite E_havedict in C_havedict. rewrite E_flags in C_flags. rewrite E_dmax in C_dmax. rewrite E_wbits in C_wbits.
  rewrite E_wsize in C_wsize. rewrite E_whave in C_whave. rewrite E_wnext in C_wnext. rewrite E_hold in C_hold.
  rewrite E_bits in C_bits. rewrite E_sane in C_sane. rewrite E_back in C_back.
  rewrite E_mode, E_last, E_wrap, E_havedict, E_flags, E_sane, E_back in *.
  unfold IS_SIZE, ISLayout.isl_SIZE in SH47.
  exists S, h. split; [exact ZS|]. split; [exact S8|]. split; [lia|]. split; [rewrite <- E_head; exact GZ|].
  split.
  { unfold ser_inf_cells.
    split; [apply (CellBridge.cell_ro_cells_C8 psegs m _ _ C_total); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_mode); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_last); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_wrap); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_havedict); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_flags); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_dmax); lia|].
    split; [apply (CellBridge.cell_ro_cells_C8 psegs m _ _ C_hold); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_bits); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_sane); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_back); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_wbits); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_wsize); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_whave); lia|].
    split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ C_wnext); lia|].
    apply (CellBridge.cell_ro_cells_C8 psegs m _ _ C_head); lia. }
  split; [unfold ser_inf_ranges, HEAD, SYNC in *; lia|].
  (* the struct in the self block: isk_blocks' grant, at the twin's self block = the model's (icoreq) *)
  destruct BL as ((blk & Hb & Ep & Er) & _). unfold IS_SIZE, HookU.HOOK_HDR in Er, Ep.
  intros a Ha. exists (is_self_blk s), blk. split; [left; reflexivity|].
  split; [first [rewrite <- E_self; exact Hb | rewrite E_self; exact Hb] | lia].
Qed.

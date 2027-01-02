(*              (Part D A-lib,           ): laws of ZdRepU.srep_def the arms cite, each stated over any srep_def (as
   LibRepU's laws are) and proved for ZdRepU's.
   - SREP_DEF_P13 (       's ask B, arm 7): the three state fields patch 13 reads inline (strstart, lookahead,
     high_water), with the struct pointer they are read through and their C ranges.
   - SREP_DEF_HA (team            ,        's arm 8 with        's lu_new_head): srep_def is kept when the header-id
     map grows (it reads the map only at the stream's own gzhead id).
   r11 (E2a): each law is proved for r10's exact form (ZdRepU.srep_def0) and carried to the twin form srep_def: the
   fields read are DREL core fields (ZdTwinU), equal in the twin. Two laws added (unit E cell E2a):
   - srep_def_HA_at_ok : LibRepP.SREP_DEF_HA srep_def (the AT-KEY shape,        's: the map agrees at the stream's own
     gzhead id);
   - srep_def_zs_ok : SREP_DEF_ZS srep_def (       's interim of arms 4 / 6 / 13: the z_stream's cells).
   r12 (          ): SREP_DEF_P17 (       's ask, arm 13's patch-17x guard: level and matches).
   r13 (          , srep_def r13): one more conjunct (dsk_sym) in srep_def_p17_ok's destruct.
   r14 (s2b           , the decided keep-reset guard): SREP_DEF_P17 names the cells the new guard loads
   (lookahead, lit_bufsize) in place of (level, matches); the name stays. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require Import ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdTwinU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SREP := (mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop).

Definition SREP_DEF_P13 (srep_def : SREP) : Prop :=
  forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds ->
    exists S, 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
      /\ ro_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 S)]
      /\ ro_cells psegs m (S + AddrU.o_deflate_state__strstart) [C4 (Z_to_bv 64 (ds_strstart ds))]
      /\ ro_cells psegs m (S + AddrU.o_deflate_state__lookahead) [C4 (Z_to_bv 64 (ds_lookahead ds))]
      /\ ro_cells psegs m (S + AddrU.o_deflate_state__high_water) [C8 (Z_to_bv 64 (ds_high_water ds))]
      /\ 0 <= ds_strstart ds < 2^32 /\ 0 <= ds_lookahead ds < 2^32 /\ 0 <= ds_high_water ds < 2^64.

Theorem srep_def0_p13_ok : SREP_DEF_P13 srep_def0.
Proof.
  intros m L HA pv z ds (S & p & gh & SAt).
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & ST0 & LA0 & SLW & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HW).
  pose proof DZ as (WB & _ & WS & _ & _ & _ & _ & _ & WSZ & _).
  unfold dsk_ranges in RG.
  pose proof (DS6u.ds6u_strstart _ _ _ _ SC) as CS. pose proof (DS6u.ds6u_lookahead _ _ _ _ SC) as CL.
  pose proof (DSLayout.dsl_high_water _ _ _ _ _ _ _ _ SC) as CH.
  unfold Segs6u.s6u_segs in CS, CL, CH. cbn [ds_strstart ds_lookahead ds_high_water set_gzhead] in CS, CL, CH.
  assert (W15 : 2 ^ ds_w_bits ds <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  exists S. split; [lia|]. split; [exact S8|]. split; [exact SH|].
  split; [exact (proj1 (proj1 ZS))|].
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ CS); lia|].
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ CL); lia|].
  split; [apply (CellBridge.cell_ro_cells_C8 psegs m _ _ CH); lia|].
  lia.
Qed.

Theorem srep_def_p13_ok : SREP_DEF_P13 srep_def.
Proof.
  intros m L HA pv z ds (ds2 & DQ & S0 & _).
  assert (E1 : ds_strstart ds2 = ds_strstart ds) by ZdTwinU.deq_eq DQ.
  assert (E2 : ds_lookahead ds2 = ds_lookahead ds) by ZdTwinU.deq_eq DQ.
  assert (E3 : ds_high_water ds2 = ds_high_water ds) by ZdTwinU.deq_eq DQ.
  pose proof (srep_def0_p13_ok m L HA pv z ds2 S0) as P. rewrite E1, E2, E3 in P. exact P.
Qed.

(** r12 (       's ask,                  , arm 13): the two state fields patch 17x reads inline, with the struct
    pointer and their 32-bit ranges.
    s2b            (the keep-reset guard decided       ; the     's       , board         THE NAME STAYS): the
    decided guard is `!full && lookahead != 0 && lit_bufsize != 0`, so the two cells are now [ds_lookahead] (state +
    0xb4) and [ds_lit_bufsize] (state + 0x1708), where the old guard read level and matches. Same shape: the
    struct pointer, two 4-byte cells, two ranges below 2^31. lookahead's range is dsk_inv's (strstart + lookahead
    within the window, w_bits <= 15); lit_bufsize's is dsizesU's (2 ^ (hash_bits - 1), hash_bits <= 16), and it is
    STRICT below (`0 < ds_lit_bufsize ds`; the     's word       ): the guard's third conjunct `lit_bufsize != 0`
    holds of every represented stream, and the arms read that here (srep_def is abstract in their Sections). *)
Definition SREP_DEF_P17 (srep_def : SREP) : Prop :=
  forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds ->
    exists S, 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
      /\ ro_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 S)]
      /\ ro_cells psegs m (S + AddrU.o_deflate_state__lookahead) [C4 (Z_to_bv 64 (ds_lookahead ds))]
      /\ ro_cells psegs m (S + AddrU.o_deflate_state__lit_bufsize) [C4 (Z_to_bv 64 (ds_lit_bufsize ds))]
      /\ 0 <= ds_lookahead ds < 2^31 /\ 0 < ds_lit_bufsize ds < 2^31.

Theorem srep_def_p17_ok : SREP_DEF_P17 srep_def.
Proof.
  intros m L HA pv z ds (ds2 & DQ & SD0 & _).
  destruct SD0 as (S & p & gh & SAt).
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & ST0 & LA0 & SLW & _).
  pose proof DZ as (WB & HB & WS & _ & _ & _ & _ & LBS & WSZ & _).
  pose proof (DS6u.ds6u_lookahead _ _ _ _ SC) as CLA.
  pose proof (MemRel.fields_nth Segs6u.s6u_segs m S _ _ 49 5896 4%nat _ SC eq_refl eq_refl) as CLB.
  unfold Segs6u.s6u_segs in CLA, CLB. cbn [ds_lookahead ds_lit_bufsize set_gzhead] in CLA, CLB.
  assert (E1 : ds_lookahead ds2 = ds_lookahead ds) by ZdTwinU.deq_eq DQ.
  assert (E2 : ds_lit_bufsize ds2 = ds_lit_bufsize ds) by ZdTwinU.deq_eq DQ.
  assert (W15 : 2 ^ ds_w_bits ds2 <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (H15 : 0 < 2 ^ (ds_hash_bits ds2 - 1) <= 2 ^ 15)
    by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  assert (RLA : 0 <= ds_lookahead ds < 2 ^ 31) by (rewrite <- E1; lia).
  assert (RLB : 0 < ds_lit_bufsize ds < 2 ^ 31) by (rewrite <- E2, LBS; lia).
  rewrite E1 in CLA. rewrite E2 in CLB.
  exists S. split; [lia|]. split; [exact S8|]. split; [exact SH|].
  split; [exact (proj1 (proj1 ZS))|].
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ CLA); lia|].
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ CLB); lia|].
  exact (conj RLA RLB).
Qed.

Definition SREP_DEF_HA (srep_def : SREP) : Prop :=
  forall (m : mem) L HA HA' pv z ds, srep_def m L HA pv z ds -> (forall k a, HA k = Some a -> HA' k = Some a) ->
    srep_def m L HA' pv z ds.

Theorem srep_def0_HA_ok : SREP_DEF_HA srep_def0.
Proof.
  intros m L HA HA' pv z ds (S & p & gh & SAt) EXT. exists S, p, gh.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & R).
  refine (conj ZS (conj PSTRM (conj S0 (conj S8 (conj SH (conj _ R)))))).
  unfold gzh_addr in *. destruct (ds_gzhead ds =? 0); [exact GZ|].
  destruct GZ as (P & H & B). exact (conj P (conj (EXT _ _ H) B)).
Qed.

Theorem srep_def_HA_ok : SREP_DEF_HA srep_def.
Proof.
  intros m L HA HA' pv z ds (ds2 & DQ & S0 & R4) EXT. exists ds2. split; [exact DQ|]. split; [|exact R4].
  exact (srep_def0_HA_ok m L HA HA' pv z ds2 S0 EXT).
Qed.

(** r11: the at-key shape (LibRepU's SREP_DEF_HA) *)
Lemma srep_def0_HA_at : forall (m : mem) L HA HA' pv z ds, srep_def0 m L HA pv z ds ->
  HA' (ds_gzhead ds) = HA (ds_gzhead ds) -> srep_def0 m L HA' pv z ds.
Proof.
  intros m L HA HA' pv z ds (S & p & gh & SAt) EK. exists S, p, gh.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & R).
  refine (conj ZS (conj PSTRM (conj S0 (conj S8 (conj SH (conj _ R)))))).
  unfold gzh_addr in *. destruct (ds_gzhead ds =? 0); [exact GZ|].
  destruct GZ as (P & H & B). rewrite <- EK in H. exact (conj P (conj H B)).
Qed.

Theorem srep_def_HA_at_ok : LibRepP.SREP_DEF_HA srep_def.
Proof.
  intros m L HA HA' pv z ds (ds2 & DQ & S0 & R4) EK. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_HA_at m L HA HA' pv z ds2 S0).
  assert (E : ds_gzhead ds2 = ds_gzhead ds) by ZdTwinU.deq_eq DQ. rewrite E. exact EK.
Qed.

(** r11: the z_stream's cells of a deflate stream (       's SREP_DEF_ZS, arms 4 / 6 / 13) *)
Definition SREP_DEF_ZS (srep_def : SREP) : Prop :=
  forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds -> exists S, zsrep m pv S z.

Theorem srep_def_zs_ok : SREP_DEF_ZS srep_def.
Proof. intros m L HA pv z ds (ds2 & _ & (S & p & gh & ZS & _) & _). exists S. exact ZS. Qed.

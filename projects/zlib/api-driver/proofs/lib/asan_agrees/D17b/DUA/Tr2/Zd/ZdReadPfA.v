(*                      (claim                   ,             ;           ; api r2         , ASan pin         , lps         ): the r2
   port of         D17b/DUA/Zd/ZdReadPfA.v (md5                                 , replay-free by grep -c) at D17b/DUA/Tr2 (       path rule):            tools/
                 (no literal to map) +              (the imports at their r2 paths); no other change. *)
(*                   (           arms 7 + 13's read laws): THE PROOFS of        's ZdReadA.SREP_DEF_P13A and        's
   ZdRead17A.SREP_DEF_P17A for             's ZdRepA.srep_defA. Both read the representation at its witnesses
   (srep_defA_at_hz): z_stream.state from zsrepA, the struct's scalars from DS6a.ds6a_scalars (strstart, lookahead and
   level by DS6a's lemmas, matches and high_water by their layout index), the shadow bytes from dsk_shA's shz0 over the
   z_stream and the struct, the struct's block from dsk_blocksA's grant (the payload HOOK_HDR_A bytes in), the C ranges
   from dsk_rangesA / dsk_invA / dsizesA / dsk_legalA; the twin's core fields equal the model state's (ZdTwinU.DEQs_f). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a DeflKitA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdRepLawsA ZdReadA ZdRead17A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqU ZdTwinU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
Module CBr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.CellBridge.

(** one byte's shadow from a zero-shadow range *)
Lemma shz0_byteR : forall (m : mem) P len x, shz0 psegs m P len -> 0 <= P -> P <= x -> x + 1 <= P + len ->
  u8ro psegs m (shadow_of x) [Z_to_bv 8 0].
Proof.
  intros m P len x H HP H1 H2.
  pose proof (DeflKitA6a.shz0_sub m P len x 1 H HP H1 H2 ltac:(lia)) as S1.
  unfold shz0, nshz in S1. replace (x + 1 - 1) with x in S1 by lia. rewrite Z.sub_diag in S1. exact S1.
Qed.

(** the representation at its witnesses, the twin's core fields at the model state's, the struct's block *)
Lemma srep_defA_openR : forall (m : mem) L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds ->
  exists ds' S p gh (blk : ablk3),
    ZdDeqU.DEQs ds ds'
    /\ rw_cells psegs m (pv + AddrA.o_z_stream__state) [C8 (Z_to_bv 64 S)]
    /\ 0 < pv /\ DSLayout.p_strm p = pv /\ 0 < S /\ S mod 8 = 0 /\ S + ZdRepA.DS_SIZE_A <= 2^47
    /\ DS6a.ds6a_scalars m S p (set_gzhead ds' gh)
    /\ ZdRepA.dsk_rangesA ds' /\ ZdRepA.dsizesA ds' /\ ZdRepA.dsk_invA ds' S p /\ ZdRepA.dsk_shA m ds' S p
    /\ ZdRepA.dsk_legalA ds
    /\ L (ds_self_blk ds) = Some blk /\ snd (fst blk) <= S /\ S + ZdRepA.DS_SIZE_A <= snd (fst blk) + snd blk.
Proof.
  intros m L HA pv z ds SR.
  unfold ZdRepA.srep_defA, ZdRepA.srep_defA_hz in SR.
  destruct SR as (ds' & DQ & (S & p & gh & SA) & _ & LG & _).
  destruct SA as (ZS & PS & S0 & S8 & _ & _ & SC & _ & _ & RG & DZ & _ & _ & _ & _ & _ & BL & _ & _ & DI & SH).
  destruct ZS as (CST & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _ & _).
  destruct BL as ((blk & LB & ES & EN) & _).
  pose proof DI as DI0.
  destruct DI0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S47 & _).
  pose proof (proj1 (ZdRepLawsA.DEQs_ids ds ds' DQ)) as EB.
  exists ds', S, p, gh, blk.
  split; [exact DQ|]. split; [exact CST|]. split; [exact PV0|]. split; [exact PS|].
  split; [exact S0|]. split; [exact S8|]. split; [exact S47|]. split; [exact SC|].
  split; [exact RG|]. split; [exact DZ|]. split; [exact DI|]. split; [exact SH|]. split; [exact LG|].
  split; [rewrite <- EB; exact LB|].
  unfold ZRepA.hka_hdr, ZRepA.HKA_FA, A_hookStmt.HOOK_HDR_A in ES. cbn in ES.
  split; [lia | exact EN].
Qed.

(** the facts both laws take from dsk_invA / dsizesA: level, lookahead, high_water and their bounds *)
Lemma dsk_factsR : forall ds S p, ZdRepA.dsk_invA ds S p -> ZdRepA.dsizesA ds ->
  0 <= ds_level ds <= 9 /\ 0 <= ds_lookahead ds < 2^31 /\ 0 <= ds_high_water ds < 2^64 /\ AddrA.img_hi <= S.
Proof.
  intros ds S p DI DZ.
  destruct DI as (_ & IL & _ & _ & _ & _ & _ & ILA & _ & _ & SIH & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & IHW & _).
  destruct DZ as (WB & _ & EWS & _ & _ & _ & _ & _ & EWZ & _).
  assert (P15 : 2 ^ ds_w_bits ds <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  split; [exact IL|]. split; [exact ILA|]. split; [|exact SIH].
  rewrite EWZ, EWS in IHW. lia.
Qed.

(** arm 7's read (patch 13x): z_stream.state, strstart, lookahead, high_water, their shadow bytes, the struct's block *)
Theorem srep_defA_p13 : ZdReadA.SREP_DEF_P13A ZdRepA.srep_defA.
Proof.
  unfold ZdReadA.SREP_DEF_P13A. intros m L HA pv z ds SR.
  destruct (srep_defA_openR m L HA pv z ds SR)
    as (ds' & S & p & gh & blk & DQ & CST & PV0 & PS & S0 & S8 & S47 & SC & RG & DZ & DI & SH & _ & LB & B1 & B2).
  destruct (dsk_factsR ds' S p DI DZ) as (_ & ILA & IHW & SIH).
  destruct RG as (_ & _ & _ & _ & ISS & _).
  assert (E1 : ds_strstart ds' = ds_strstart ds) by (ZdTwinU.deq_eq DQ).
  assert (E2 : ds_lookahead ds' = ds_lookahead ds) by (ZdTwinU.deq_eq DQ).
  assert (E3 : ds_high_water ds' = ds_high_water ds) by (ZdTwinU.deq_eq DQ).
  pose proof (DS6a.ds6a_strstart _ _ _ _ SC) as C172. pose proof (DS6a.ds6a_lookahead _ _ _ _ SC) as C180.
  pose proof (MemRel.fields_nth _ _ _ _ _ 58 5952 8%nat _ SC eq_refl eq_refl) as C5944.
  cbn [ds_strstart ds_lookahead ds_high_water set_gzhead] in C172, C180, C5944.
  rewrite E1 in C172, ISS. rewrite E2 in C180, ILA. rewrite E3 in C5944, IHW.
  destruct SH as (SHZ & SHS & _). rewrite PS in SHZ.
  change ZdRepA.DS_SIZE_A with 5968 in SHS, S47, B2.
  exists S, blk.
  split; [exact S0|]. split; [exact S8|]. split; [exact LB|]. split; [exact B1|]. split; [exact B2|].
  split; [exact (proj1 CST)|].
  split; [exact (CBr.cell_ro_cells_C4 psegs m (S + 172) _ C172 ltac:(lia) ltac:(lia))|].
  split; [exact (CBr.cell_ro_cells_C4 psegs m (S + 180) _ C180 ltac:(lia) ltac:(lia))|].
  split; [exact (CBr.cell_ro_cells_C8 psegs m (S + 5952) _ C5944 ltac:(lia) ltac:(lia))|].
  split; [exact (shz0_byteR m pv 112 (pv + 56) SHZ ltac:(lia) ltac:(lia) ltac:(lia))|].
  split; [exact (shz0_byteR m S 5968 (S + 172) SHS ltac:(lia) ltac:(lia) ltac:(lia))|].
  split; [exact (shz0_byteR m S 5968 (S + 180) SHS ltac:(lia) ltac:(lia) ltac:(lia))|].
  split; [exact (shz0_byteR m S 5968 (S + 5952) SHS ltac:(lia) ltac:(lia) ltac:(lia))|].
  lia.
Qed.

(** arm 13's read (the new guard, candidate c4): z_stream.state, lookahead (state + 180), lit_bufsize (state + 5896),
    their shadow bytes, the struct's block. Before the guard's lay the two fields were level and matches. *)
Theorem srep_defA_p17 : ZdRead17A.SREP_DEF_P17A ZdRepA.srep_defA.
Proof.
  unfold ZdRead17A.SREP_DEF_P17A. intros m L HA pv z ds SR.
  destruct (srep_defA_openR m L HA pv z ds SR)
    as (ds' & S & p & gh & blk & DQ & CST & PV0 & PS & S0 & S8 & S47 & SC & RG & DZ & DI & SH & LG & LB & B1 & B2).
  destruct (dsk_factsR ds' S p DI DZ) as (_ & ILA & _ & SIH).
  destruct DZ as (_ & HB & _ & _ & _ & _ & _ & ELB & _).
  assert (ILB : 0 < ds_lit_bufsize ds' < 2 ^ 31).
  { rewrite ELB. split; [apply Z.pow_pos_nonneg; lia|].
    apply Z.le_lt_trans with (2 ^ 15); [apply Z.pow_le_mono_r; lia | reflexivity]. }
  assert (E1 : ds_lookahead ds' = ds_lookahead ds) by (ZdTwinU.deq_eq DQ).
  assert (E2 : ds_lit_bufsize ds' = ds_lit_bufsize ds) by (ZdTwinU.deq_eq DQ).
  pose proof (DS6a.ds6a_lookahead _ _ _ _ SC) as C180.
  pose proof (MemRel.fields_nth _ _ _ _ _ 49 5896 4%nat _ SC eq_refl eq_refl) as C5896.
  cbn [ds_lookahead ds_lit_bufsize set_gzhead] in C180, C5896.
  rewrite E1 in C180, ILA. rewrite E2 in C5896, ILB.
  destruct SH as (SHZ & SHS & _). rewrite PS in SHZ.
  change ZdRepA.DS_SIZE_A with 5968 in SHS, S47, B2.
  exists S, blk.
  split; [exact S0|]. split; [exact S8|]. split; [exact LB|]. split; [exact B1|]. split; [exact B2|].
  split; [exact (proj1 CST)|].
  split; [exact (CBr.cell_ro_cells_C4 psegs m (S + 180) _ C180 ltac:(lia) ltac:(lia))|].
  split; [exact (CBr.cell_ro_cells_C4 psegs m (S + 5896) _ C5896 ltac:(lia) ltac:(lia))|].
  split; [exact (shz0_byteR m pv 112 (pv + 56) SHZ ltac:(lia) ltac:(lia) ltac:(lia))|].
  split; [exact (shz0_byteR m S 5968 (S + 180) SHS ltac:(lia) ltac:(lia) ltac:(lia))|].
  split; [exact (shz0_byteR m S 5968 (S + 5896) SHS ltac:(lia) ltac:(lia) ltac:(lia))|].
  lia.
Qed.

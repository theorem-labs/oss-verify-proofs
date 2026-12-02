(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Zd/ZdSetDictA5.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Zd/ZdSetDictA5.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   No hand rows (declines_a1: only 65536 value bounds). Same names. *)
(*              (ASan deflate, deflateSetDictionary's whole call): the dictionary's kept part at fill_window's entry
   (dict_tailA: its bytes, its slice, its place, for the cut asd_dp / asd_dl the head pieces make) and the path that
   neither runs adler32 nor clears the hash (sd_path0nA: wrap neither 1 nor 2, the dictionary shorter than the window
   or wrap <> 0): A_sdStmt.asdA_enter0n, ZdSetDictA3.srep_w0A for the stores, then ZdSetDictA2.sd_body_evtA, the result
   being the model's (ZdSetDictA4.sd_FxA through fin_srepA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require SetDict6uD FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA ShadowKitA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdRepLawsA ZdDeflRepA ZdStmtA ZdSetDictBrA ZdSetDictA2 ZdSetDictA3 ZdSetDictA4 A_ckitF A_sd2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_sdStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqDictU4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdSetDictU3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdSetDictU4.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

(** the dictionary's last bytes (U's ZdSetDictU4.tail_bytes on this image) *)
Lemma tail_bytesA : forall (m : mem) dp (d : list Z) k, 0 <= k <= zlength d ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> bytes_at psegs m (dp + k) (Stdio.to_bytes (zskipn k d)).
Proof.
  intros m dp d k Hk H. unfold Stdio.to_bytes, zskipn in *.
  rewrite <- (firstn_skipn (Z.to_nat k) d) in H. rewrite map_app in H.
  apply (bytes_at_app psegs) in H as [_ H]. rewrite length_map, length_firstn in H.
  assert (E : Z.of_nat (Nat.min (Z.to_nat k) (length d)) = k) by (unfold zlength in Hk; lia).
  rewrite E in H. exact H.
Qed.

(** ** the dictionary's kept part, after a write set apart from the whole dictionary and off the shadow band *)
Lemma dict_tailA : forall RNG (m m1 : mem) W L pv X lo sp dp (d : list Z) wsz,
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun b => 0 <= b < 256) d -> zlength d < 2 ^ 31 -> 0 < dp ->
  (dp + zlength d <= lo \/ sp <= dp) ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a) ->
  ZdStmtA.slice_okA RNG m dp (Z.max 1 (zlength d)) -> 0 < wsz ->
  munch W m m1 -> wmono psegs m m1 -> disjoint_from W dp (zlength d) ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  let inb := if wsz <=? zlength d then zskipn (zlength d - wsz) d else d in
  let inp := asd_dp dp (zlength d) wsz in
  zlength inb = asd_dl (zlength d) wsz /\ bytes_at psegs m1 inp (Stdio.to_bytes inb)
  /\ Forall (fun b => 0 <= b < 256) inb /\ zlength inb < 2 ^ 32 /\ 0 < inp
  /\ (inp + zlength inb <= lo \/ sp <= inp)
  /\ (forall a, inp - 1 <= a < inp + zlength inb -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a)
  /\ ZdStmtA.slice_okA RNG m1 inp (Z.max 1 (zlength inb)) /\ zlength inb <= zlength d
  /\ dp <= inp /\ inp + zlength inb = dp + zlength d.
Proof.
  intros RNG m m1 W L pv X lo sp dp d wsz BI DB DL DP0 DIL IAP RD WS MU WM DJ BAND inb inp.
  pose proof (zlength_nonneg d) as DL0.
  assert (RD1 : ZdStmtA.slice_okA RNG m1 dp (Z.max 1 (zlength d))) by exact (ZdSetDictA2.slice_munchA RNG m m1 W _ _ RD MU WM BAND).
  assert (BI1 : bytes_at psegs m1 dp (Stdio.to_bytes d)).
  { eapply bytes_at_transport; [exact BI | exact MU |]. unfold Stdio.to_bytes. rewrite length_map. exact DJ. }
  subst inb inp. unfold asd_dp, asd_dl.
  destruct (wsz <=? zlength d) eqn:E.
  - apply Z.leb_le in E. rewrite ZdSetDictU4.zlength_zskipn by lia.
    split; [lia|].
    split; [apply tail_bytesA; [lia | exact BI1]|].
    split; [apply ZdSetDictU4.Forall_zskipn; exact DB|].
    split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros a Ha; apply IAP; lia|].
    split; [apply (ZdSetDictBrA.slice_subA RNG m1 dp (Z.max 1 (zlength d))); [exact RD1 | lia | lia]|].
    split; [lia|]. split; lia.
  - split; [reflexivity|]. split; [exact BI1|]. split; [exact DB|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [exact IAP|]. split; [exact RD1|]. split; [lia|]. split; lia.
Qed.

(** ** the path with neither adler32 nor CLEAR_HASH *)

Section Path0n.
Context {rc : runConstT}.

Lemma sd_path0nA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z X S p gh
    (d : list Z) dp lo sp (Q : machine_state -> Prop)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  mem_inv psegs m -> rt_cellsA m -> Ck6aStmt.ck_tabs_shz0 m ->
  stk psegs m lo sp -> lo + 4720 <= sp -> AddrA.img_hi <= lo -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  stk_shz0 psegs m sp 4720 ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv X) ->
  rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN -> rng RNG Ck6aStmtF.IMGSH6A_RLO Ck6aStmtF.IMGSH6A_RLEN ->
  rng RNG (sp - 4720) 4720 -> ZdStmtA.slice_okA RNG m pv 112 ->
  (forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun b => 0 <= b < 256) d -> zlength d < 2 ^ 31 -> 0 < dp ->
  (dp + zlength d <= lo \/ sp <= dp) ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA X) a) ->
  ZdStmtA.slice_okA RNG m dp (Z.max 1 (zlength d)) ->
  drk_status_ok (ds_status X) -> ds_wrap X <> 1 -> ds_wrap X <> 2 -> ds_lookahead X = 0 ->
  (zlength d < ds_w_size X \/ ds_wrap X <> 0) ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X -> 0 <= arr_get (ds_head X) i < 65536) ->
  ds_block_start X <= ds_strstart X -> ds_strstart X - ds_block_start X <= 2 ^ 61 ->
  (ds_wrap X = 0 -> ds_block_start X = ds_strstart X) ->
  let Fx := ZdSetDictA4.sd_FxA X z (ds_wrap X) d in
  (forall (m' : mem) (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word),
     munch (ZdStmtA.strm_ivlsA L pv X ++ [(lo, sp)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
     stk psegs m' lo sp ->
     ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (zstrm_of_cs (ds_strm Fx)) Fx S p gh ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) b1 b2 b3 b4 b5 b6 b7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) x13 x14
             x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_SD) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc za zf hdr m L HA pv z X S p gh d dp lo sp Q x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20
         x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
         SA H0 ZA ZF MI RTC CKT ST SPL LIH LHM SP47 SP16 SSH SAP RI RS RF RV RB BI DB DL DP0 DIL IAP RD SOK W1 W2 L0
         NCL PB HB BSS BSR BSE Fx K.
  destruct (ZdSetDictA4.sd_entryA RNG za zf hdr m L HA pv z X S p gh lo sp SA H0 ltac:(clear - SPL; lia) LIH LHM SP47
              SP16 SAP RI ltac:(apply (rng_sub RNG (sp - 4720) 4720); [exact RF | clear; lia | clear; lia]) RV RB)
    as (GEO & FP & C56 & CS0 & C48 & C80 & C180 & SZP & SZS & (nxt & avl & outp & cap & NXR & AVR & CPV & CNO & CAO)).
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PBf & BL & WR & AP & DI & SH).
  pose proof ZS as ZS0. destruct ZS0 as (_ & _ & _ & _ & _ & _ & _ & CAD & _ & _ & _ & _ & ADR & _ & _ & _ & _).
  pose proof RG as (_ & _ & _ & WRR & SSR & _ & _ & _).
  pose proof DZ as (WB & _ & EWS & _ & EHS & _ & _ & _ & EWIN & LW & LP & LH & _ & _).
  pose proof DI as (WR2 & _ & _ & _ & _ & _ & SS0 & _ & SSW & _ & _ & _ & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  assert (WS9 : 512 <= ds_w_size X <= 32768).
  { rewrite EWS. split; [change 512 with (2 ^ 9) | change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia. }
  pose proof (zlength_nonneg d) as DL0.
  destruct (ZdSetDictBrA.slice_atA RNG m dp _ RD ltac:(clear; lia)) as (_ & (DAM & _) & _).
  assert (DPB : dp + Z.max 1 (zlength d) + 8 <= 2 ^ 47) by (clear - DAM; unfold amem_rng, SHB, HIGHMEM_LO in DAM; lia).
  (* the regions' blocks and their side of the free stack *)
  unfold ZdRepA.dsk_apartA in AP.
  rewrite LW in AP, W47. rewrite LP in AP, P47. rewrite LH in AP, H47.
  change ZdRepA.DS_SIZE_A with 5968 in AP.
  cbn [ZdRepA.all_apartA] in AP. destruct AP as (AV & AS & _).
  apply Forall_cons_iff in AV as [_ AV]. apply Forall_cons_iff in AV as [AVW AV].
  apply Forall_cons_iff in AV as [AVP AV]. apply Forall_cons_iff in AV as [AVH AV].
  apply Forall_cons_iff in AV as [AVB _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  cbn [fst snd] in AVW, AVP, AVH, AVB, ASW, ASP, ASH, ASB.
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  rewrite LW in GW. rewrite LP in GP. rewrite LH in GH.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IW GW) as KW.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IP GP) as KP.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IH GH) as KH.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IB GB) as KB.
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ _ S _ H0 IS GS) as (lS & hS & IBS & LS1 & LS2 & _).
  change ZdRepA.DS_SIZE_A with 5968 in LS2.
  rewrite L0 in C180.
  (* zlib 1.4: the head reads block_start and strstart (the wrap == 0 test, A_sdStmt.asdA_enter0n) *)
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIHs & _ & SAMs & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in SAMs.
  assert (MSS : MemRel.mapped m S 5968).
  { destruct WR as (WRS & _). change ZdRepA.DS_SIZE_A with 5968 in WRS.
    apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIHs]. }
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAMs; unfold amem_rng, SHB, HIGHMEM_LO in SAMs; lia).
  assert (C152 : rw_cells psegs m (S + 152) [C8 (Z_to_bv 64 (ds_block_start X mod 2 ^ 64))]).
  { rewrite Z_to_bv_mod64.
    apply A_ckitF.rw_of_cell8; [exact (DS6a.ds6a_block_start _ _ _ _ SC)
                              | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia]
                              | clear - S0; lia | clear - SB0; lia]. }
  assert (C172 : rw_cells psegs m (S + 172) [C4 (Z_to_bv 64 (ds_strstart X))]).
  { apply A_ckitF.rw_of_cell4; [exact (DS6a.ds6a_strstart _ _ _ _ SC)
                              | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia]
                              | clear - S0; lia | clear - SB0; lia]. }
  assert (BSQ : ds_wrap X = 0 -> ds_block_start X mod 2 ^ 64 = ds_strstart X).
  { intros W0. rewrite (BSE W0). apply Z.mod_small. clear - SSR. lia. }
  (* the head: wrap := 0, the cut, next_in / avail_in saved and set; at fill_window's entry *)
  apply (A_sd2F.asdA_enter0n_ok RNG F fc sp lo pv S Q m za zf (ds_status X) dp (zlength d) (ds_wrap X) (ds_w_size X)
           nxt avl (ds_block_start X mod 2 ^ 64) (ds_strstart X)
           x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           GEO FP ST MI RTC C56 CPV CS0 C48 C80 C152 C172 C180 SZP SZS ZA ZF SOK ltac:(clear - DP0 DPB; lia)
           ltac:(clear - DL DL0; lia) WRR W1 W2 ltac:(clear - WS9; lia) NXR AVR ltac:(clear - DP0 DPB DL0; lia) NCL
           ltac:(apply Z.mod_pos_bound; clear; lia) ltac:(clear - SSR; lia) BSQ).
  intros m1 jA jB t0 a3 a4 a6 a7 u3 u5 u6 u8 MU1 WM1 MI1 RT1 ST1 FR1 C561 CPV1 CS01 C481 C801 C1521 C1721 C1801 SZP1
         SZS1.
  set (WH := [(sp - 304, sp); (pv, pv + 12); (S + 48, S + 52)]) in *.
  assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside WH x).
  { intros x Hx. unfold WH. cbn [outside]. clear - Hx G4 G7 G11. unfold amem_rng in G7, G11.
    repeat split; try exact I; lia. }
  (* the dictionary's kept part *)
  assert (DJD : disjoint_from WH dp (zlength d)).
  { unfold WH. cbn [disjoint_from].
    split; [clear - DIL SPL; lia|].
    split; [apply (ZdSetDictU3.fp_disj (LibRepA.fp_strmA pv) pv (pv + 12) dp (zlength d) DL0);
            [intros x Hx; exact (proj1 (IAP x Hx)) | intros x Hx; unfold LibRepA.fp_strmA; clear - Hx; lia | clear; lia]|].
    split; [apply (ZdSetDictU3.fp_disj (LibRepA.fp_blksA L (LibRepA.def_blksA X)) (S + 48) (S + 52) dp (zlength d) DL0);
            [intros x Hx; exact (proj2 (IAP x Hx))
            | intros x Hx; apply (ZdSetDictBrA.grant_fpA hdr L _ _ S ZdRepA.DS_SIZE_A x H0 IS GS);
              unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE; clear - Hx; lia
            | clear; lia]|].
    exact I. }
  destruct (dict_tailA RNG m m1 WH L pv X lo sp dp d (ds_w_size X) BI DB DL DP0 DIL IAP RD ltac:(clear - WS9; lia)
              MU1 WM1 DJD BAND1)
    as (ELN & BI1 & DB1 & DL1 & I01 & IL1 & IAP1 & RD1 & LEd & DPI & EIE).
  pose proof (ZdSetDictA4.cut_keepA X z (ds_wrap X) d NCL) as EC.
  set (inb := if ds_w_size X <=? zlength d then zskipn (zlength d - ds_w_size X) d else d) in *.
  set (inp := asd_dp dp (zlength d) (ds_w_size X)) in *.
  set (X0 := set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z))) 0) in *.
  (* the stream after the cursor stores *)
  apply A_ckitF.rw_split1 in CPV1 as [CNI1 CAI1].
  assert (CNO1 : rw_cells psegs m1 (pv + 24) [C8 (Z_to_bv 64 outp)]).
  { eapply rw_cells_transport; [exact CNO | exact MU1 | exact WM1 |]. unfold WH. cbn [disjoint_from cells_size csize].
    clear - G8 SPL G13. repeat split; try exact I; lia. }
  assert (CAO1 : rw_cells psegs m1 (pv + 32) [C4 (Z_to_bv 64 cap)]).
  { eapply rw_cells_transport; [exact CAO | exact MU1 | exact WM1 |]. unfold WH. cbn [disjoint_from cells_size csize].
    clear - G8 SPL G13. repeat split; try exact I; lia. }
  assert (CAD1 : rw_cells psegs m1 (pv + 96) [C8 (Z_to_bv 64 (zs_adler z))]).
  { eapply rw_cells_transport; [exact CAD | exact MU1 | exact WM1 |]. unfold WH. cbn [disjoint_from cells_size csize].
    clear - G8 SPL G13. repeat split; try exact I; lia. }
  assert (ZS1 : ZRepA.zsrepA ZdRepA.zmsg_defA za zf m1 pv S z).
  { rewrite <- (ZdSetDictA3.zs_set_adler_idA z).
    apply (ZdSetDictA3.zsrep_storeA _ za zf m m1 pv S z WH (Z_to_bv 64 inp) (Z_to_bv 64 (asd_dl (zlength d) (ds_w_size X)))
             (zs_adler z) ZS MU1 WM1); [| | apply A_ckitF.rw_cons; [exact CNI1 | exact CAI1] | exact CAD1 | exact ADR].
    - unfold WH. cbn [disjoint_from]. clear - G8 SPL G13. repeat split; try exact I; lia.
    - unfold WH. cbn [disjoint_from]. clear - G8 SPL G13. repeat split; try exact I; lia. }
  (* the representation at fill_window's entry: the twin with wrap 0 *)
  assert (SA1 : ZdRepA.srep_defA_at_hz za zf hdr m1 L HA pv z X0 S p gh).
  { apply (ZdSetDictA3.srep_w0A za zf hdr m m1 L HA pv z z (set_strm X (cstrm_of_call (mkZCall [] 0 z))) S p gh WH
             (ZdSetDictA3.srep_set_strmA _ _ _ _ _ _ _ _ _ _ _ _ _ SA) MU1 WM1); [| | | | | | | exact ZS1 | exact C481].
    - unfold WH. cbn [disjoint_from]. clear - G12 SPL G13. repeat split; try exact I; lia.
    - unfold WH. cbn [disjoint_from]. clear - G12 SPL G13. repeat split; try exact I; lia.
    - change (disjoint_from WH (p_window p) (arr_len (ds_window X))). rewrite LW.
      unfold WH. cbn [disjoint_from]. clear - KW SPL AVW ASW. repeat split; try exact I; lia.
    - change (disjoint_from WH (p_prev p) (2 * arr_len (ds_prev X))). rewrite LP.
      unfold WH. cbn [disjoint_from]. clear - KP SPL AVP ASP. repeat split; try exact I; lia.
    - change (disjoint_from WH (p_head p) (2 * arr_len (ds_head X))). rewrite LH.
      unfold WH. cbn [disjoint_from]. clear - KH SPL AVH ASH. repeat split; try exact I; lia.
    - change (disjoint_from WH (p_pending_buf p) (arr_len (ds_pending_buf X))).
      unfold WH. cbn [disjoint_from]. clear - KB SPL AVB ASB. repeat split; try exact I; lia.
    - exact BAND1. }
  (* the shadow and the slices at fill_window's entry *)
  assert (SSH1 : stk_shz0 psegs m1 (sp - 304) 4416).
  { unfold stk_shz0 in *.
    apply (A_u32.shz0_munch psegs WH m m1); [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia | clear; lia
                                            | exact BAND1 | | exact MU1].
    apply (ShadowKitA.shz0_sub psegs m (sp - 4720) 4720);
      [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia | exact SSH]. }
  assert (CKT1 : Ck6aStmt.ck_tabs_shz0 m1).
  { destruct CKT as (K1 & K2 & K3). unfold Ck6aStmt.ck_tabs_shz0.
    split; [apply (A_u32.shz0_munch psegs WH m m1); [clear; lia | clear; lia | clear; lia
                                                    | exact BAND1 | exact K1 | exact MU1]|].
    split; [apply (A_u32.shz0_munch psegs WH m m1); [clear; lia | clear; lia | clear; lia
                                                    | exact BAND1 | exact K2 | exact MU1]|].
    apply (A_u32.shz0_munch psegs WH m m1); [clear; lia | clear; lia | clear; lia
                                            | exact BAND1 | exact K3 | exact MU1]. }
  assert (RV1 : ZdStmtA.slice_okA RNG m1 pv 112) by exact (ZdSetDictA2.slice_munchA RNG m m1 WH _ _ RV MU1 WM1 BAND1).
  assert (RB1 : forall b blk, In b (LibRepA.def_blksA X0) -> L b = Some blk ->
                  ZdStmtA.slice_okA RNG m1 (snd (fst blk)) (snd blk))
    by (intros b blk Hb Hl; exact (ZdSetDictA2.slice_munchA RNG m m1 WH _ _ (RB b blk Hb Hl) MU1 WM1 BAND1)).
  (* the body and the tail *)
  apply (ZdSetDictA2.sd_body_evtA RNG F fc za zf hdr m1 L HA pv z X0 S p gh inb inp lo sp cap outp Q nxt avl
           (ds_wrap X) jA jB x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x3 x4 t0 x6 x7 (Z_to_bv 64 inp) (Z_to_bv 64 (asd_dl (zlength d) (ds_w_size X))) a3 a4
           (Z_to_bv 64 (pv + 8)) a6 a7 u3 (Z_to_bv 64 (S + 80)) u5 u6 u8 x28 x29 x30 x31
           GEO FP ST1 MI1 RT1 FR1 NXR AVR ltac:(clear - WR2; lia) SA1 H0).
  - unfold ZdDeflRepA.zs_cursorsA. rewrite ELN.
    split; [rewrite Z.add_0_r; exact CNI1|]. split; [eapply A_ckitF.rw_at_eq; [| exact CAI1]; cbn; clear; lia|].
    split; [exact CNO1 | exact CAO1].
  - exact BI1.
  - exact CKT1.
  - clear - SPL; lia.
  - exact LHM.
  - exact SSH1.
  - exact SAP.
  - exact RI.
  - exact RS.
  - apply (rng_sub RNG (sp - 4720) 4720); [exact RF | clear; lia | clear; lia].
  - exact RV1.
  - exact RB1.
  - exact I01.
  - exact IL1.
  - exact IAP1.
  - exact RD1.
  - exact DB1.
  - exact DL1.
  - reflexivity.
  - exact L0.
  - exact PB.
  - exact HB.
  - unfold FillWin6uA.BSI. change (ds_strstart X - 2 ^ 62 <= ds_block_start X < 2 ^ 62). clear - BSS BSR SSR. lia.
  - change (ds_strstart X - ds_block_start X + zlength inb <= 2 ^ 62). clear - BSR DL1. lia.
  - intros m' t0' t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 MUb WMb MIb RTb STb SRb.
    apply (K m' t0' t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6); [| exact (wmono_trans psegs m m1 m' WM1 WMb) | exact MIb
                                                         | exact RTb | exact STb |].
    + apply (munch_trans _ m m1 m'); [| exact MUb].
      eapply munch_weaken; [| exact MU1]. intros x Hx.
      apply ZdSetDictA2.outside_appA in Hx as [Hx1 Hx2].
      unfold ZdStmtA.strm_ivlsA in Hx1. cbn [outside] in Hx1, Hx2. destruct Hx1 as [Hpv Hbl]. destruct Hx2 as [Hst _].
      pose proof (ZdSetDictA2.outside_inA _ _ _ _ Hbl IBS) as NS.
      unfold WH. cbn [outside]. clear - Hpv Hst NS SPL LS1 LS2. repeat split; try exact I; lia.
    + unfold Fx, ZdSetDictA4.sd_FxA. rewrite EC. cbn [fst snd]. rewrite ZdSetDictA4.load_callA.
      apply (ZdSetDictA4.fin_srepA za zf hdr m' L HA pv S p gh _ X0 (ds_wrap X) (ds_strm X0)); [| exact SRb].
      rewrite kz_outer, kz_fill_window, kz_set_strm. reflexivity.
Qed.

End Path0n.

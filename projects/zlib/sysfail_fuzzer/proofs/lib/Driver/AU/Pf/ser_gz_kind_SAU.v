(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32AW.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr SysStep RunConst Frame Mem MState Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA RTlsA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA RtCellsA RtCellsHeapA Callee6a CalleeI6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serKeptA A_serStrA A_serStrAW A_serfrSAU A_serU32A A_serbytesF A_vnvA A_minvA NoteKitA ShzArithA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_raw_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import ser_gz_raw_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation fb f := (ABase.mkABlock (ABase.ABFake 3) f (AFake_iface.fk_fsize 3)).
Definition gz_word_streamSAU n eof tell err msg (str : list byte) :=
  (((((((([71] ++ DslState.ser_u32 (bv_swrap 32 (n mod 2^64 + 0))) ++ DslState.ser_u32 eof)
     ++ DslState.ser_u32 (Z.shiftr (bv_signed (wz eof)) 31)) ++ DslState.ser_u32 (bv_swrap 32 (tell mod 2^64 + 0)))
     ++ DslState.ser_u32 (Z.shiftr (bv_signed (wz tell)) 32)) ++ DslState.ser_u32 (bv_swrap 32 (bv_unsigned (wz err))))
     ++ DslState.ser_u32 (Z.shiftr (bv_signed (wz (bv_swrap 32 (bv_unsigned (wz err))))) 31))
     ++ DslState.ser_str (if msg =? 0 then None else Some (map bv_unsigned str))).

Lemma gz_word_stream_modelSAU : forall n eof tell err r str,
  -2^31 <= eof < 2^31 -> -2^31 <= err < 2^31 ->
  gz_word_streamSAU n eof tell err r str =
    DslState.ser_tag 71 ++ DslState.ser_u32 n ++ DslState.ser_i64 eof ++ DslState.ser_i64 tell ++ DslState.ser_i64 err ++
      DslState.ser_str (if r =? 0 then None else Some (map bv_unsigned str)).
Proof.
  intros n eof tell err r str EO ER.
  pose proof (ser_gz_raw_SU.gz_stream_eq [] n eof tell err (if r =? 0 then None else Some (map bv_unsigned str)) EO ER) as E.
  unfold gz_word_streamSAU. rewrite <- (Z.land_ones n 64) by lia. rewrite <- (Z.land_ones tell 64) by lia. exact E.
Qed.

Local Lemma bytes_of_known : forall segs (m : mem) (k : nat) a, 0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
  (forall i, (i < k)%nat -> exists b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (a + Z.of_nat i)) = Some b) ->
  exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at segs m a bs /\ length bs = k.
Proof.
  intros segs m k. induction k as [|k IH]; intros a H0 H1 H.
  - exists []. split; [| reflexivity]. split; [lia|]. split; [cbn [length]; lia|].
    intros i Hi. cbn [length] in Hi. lia.
  - destruct (H 0%nat ltac:(lia)) as (b & Hb). rewrite Z.add_0_r in Hb.
    assert (H' : forall i, (i < k)%nat -> exists b', mrd segs m (wa (a + 1 + Z.of_nat i)) = Some b').
    { intros i Hi. destruct (H (S i) ltac:(lia)) as (b' & E). exists b'.
      replace (a + 1 + Z.of_nat i) with (a + Z.of_nat (S i)) by lia. exact E. }
    destruct (IH (a + 1) ltac:(lia) ltac:(lia) H') as (bs & (B0 & B1 & B2) & L).
    exists (b :: bs). split; [| cbn [length]; lia].
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. exact Hb.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B2. cbn [length] in Hi. lia.
Qed.

Local Lemma gz_padding : forall (m m' : mem) a sl,
  AddrAUS.img_hi <= a -> bytes_at psegsAUS m a sl -> wmono psegsAUS m m' ->
  exists sl', bytes_at psegsAUS m' a sl' /\ length sl' = length sl.
Proof.
  intros m m' a sl HI (A & E & RD) WM. apply bytes_of_known; [exact A|exact E|].
  intros i Hi. specialize (RD i Hi). destruct (nth_error sl i) as [b|] eqn:N; [|apply nth_error_None in N; lia].
  assert (U : bv_unsigned (wa (a + Z.of_nat i)) = a + Z.of_nat i) by (apply wa_unsigned; lia).
  rewrite ref_mrd_overlay in RD |- * by lia.
  assert (H : wview psegsAUS m (wa (a+Z.of_nat i)) <> None) by (rewrite ref_wview_overlay by lia; congruence).
  specialize (WM _ H). rewrite ref_wview_overlay in WM by lia. destruct (m' _) as [b'|]; [eauto|contradiction].
Qed.

Local Lemma gz_read_string : forall (m : mem) r str sl,
  bytes_at psegsAUS m r (str ++ Z_to_bv 8 0 :: sl) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.rdn psegsAUS m (wz r) (length str + S (length sl)) = Some (str ++ Z_to_bv 8 0 :: sl).
Proof.
  intros m r str sl B. pose proof (bytes_at_rdn psegsAUS m r _ 0 (length (str ++ Z_to_bv 8 0 :: sl)) B ltac:(lia)) as R.
  rewrite Z.add_0_r in R. cbn [skipn] in R. rewrite firstn_all in R. rewrite length_app in R; exact R.
Qed.

Section Kind.
  Context {rc : runConstT}.
  Local Open Scope Z_scope.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.

  Variables (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate)
    (LB : list ABase.ablock) (RNG : footprint) (SPF f S lo W : Z).
  Let sp := SPF + -160.
  Let q := shadow_of f.
  Let QS := shadow_of S.
  Let BL := fb f :: LB.
  Let win := A_vnvA.vnv_entW L lo sp ++ [(S,S+20)].
  Let small := [(f,f+512);(q,q+64);(S,S+20);(sp-16,sp)].

  Local Lemma gz_small_out : forall m,
    gz_scalar_preSAU AI L st BL RNG S QS sp lo W [] m ->
    f mod 64 = 0 -> ABase.al_fake L <= f -> f + 512 <= ABase.al_fake L + AFake_iface.FAKESZ ->
    forall x, 0 <= x < 2^64 -> A_serKeptA.ser_keptA LB win x -> outside small x.
  Proof.
    intros m (_ & SH & _ & _ & SS & _ & _ & LA & ROOM & WM & _ & SPH & _ & _ & _ & _ & _ & HA & BK & FA & _) F64 F0 FE x XR K.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (BF : ABase.ablk f (f+512)) by exact (BK (fb f) (or_introl eq_refl)).
    assert (SEP : forall b, In b LB -> f+512 <= ABase.ab_addr b \/ ABase.ab_addr b + ABase.ab_size b <= f).
    { intros b B. pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
      change (List.NoDup (fb f :: LB)) in ND. inversion ND as [|? ? NO _]; subst.
      apply (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ (fb f) b HA (or_introl eq_refl) (or_intror B)).
      intros E. apply NO. rewrite E. exact B. }
    destruct K as [O|[(b & B & R)|(a & (c & A & n & B & R) & ->)]].
    - unfold win,A_vnvA.vnv_entW in O. cbn [app outside] in O. unfold small,q; cbn [outside].
      clear - O F0 FE F64 ROOM WM. rewrite !ShzArithA.shadow_of_div in *. unfold AFake_iface.FAKESZ in *.
      repeat split; try exact I; Z.div_mod_to_equations; lia.
    - pose proof (BK b (or_intror B)) as AB. pose proof (SEP b B) as DJ.
      unfold small,q. cbn [outside]. clear - R DJ AB BF SH LA ROOM WM SS AL AH.
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO in *. rewrite ShzArithA.shadow_of_div. unfold SHB.
      repeat split; try exact I; Z.div_mod_to_equations; lia.
    - pose proof (BK _ (or_intror B)) as AB. pose proof (SEP _ B) as DJ.
      cbn [ABase.ab_addr ABase.ab_size] in AB,DJ. unfold small,q; cbn [outside].
      clear - AB DJ BF R SH LA ROOM WM SS AL AH F64. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO in *.
      rewrite !ShzArithA.shadow_of_div. unfold SHB. repeat split; try exact I; Z.div_mod_to_equations; lia.
  Qed.

  Local Lemma gz_heap_small : forall D m m',
    AHEAPa L RNG st BL m -> munch D m m' -> wmono psegsAUS m m' ->
    Forall (fun iv : Z*Z => AMalloc_iface.aclient_range (AMalloc_iface.aci AI) BL (ATOP+4096) (fst iv) (snd iv-fst iv)) D ->
    AHEAPa L RNG st BL m'.
  Proof. intros. eapply AMalloc_iface.AI_frame; eassumption. Qed.

  Local Lemma gz_hblk : forall m p id k,
    AHEAPa L RNG st BL m -> In (ABase.HB id p k) LB -> p mod 8 = 0 -> 248 <= k -> amem_rng p 248 ->
    gz_blkA m p.
  Proof.
    intros m p id k HA B P8 PK A. pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA (or_intror B)) as (P0 & _).
    change (AddrAUS.img_hi <= p) in P0.
    pose proof (A_serKeptA.ser_heap_shzA AI L RNG st BL m id p k p 248 HA (or_intror B) ltac:(lia) ltac:(lia) ltac:(lia)) as (r & RL & RD).
    unfold shz_last_ok in RL. assert (Z : r = 0) by (destruct RL as [->|R]; [reflexivity|Z.div_mod_to_equations; lia]).
    subst r. split; [exact P8|]. split; [|exact A]. unfold shz0,shz_bytes in *. rewrite (nshz_248 p ltac:(lia) P8) in *. exact RD.
  Qed.

  Local Lemma gz_call_queries : forall m m' p mode past pos skip err msg0 id k,
    In (ABase.HB id p k) LB -> 248 <= k ->
    gztell_cells psegsAUS m p mode past pos skip -> gzerror_cells psegsAUS m p mode err msg0 ->
    A_serKeptA.ser_keepA LB win m m' ->
    gzeof_cells psegsAUS m' p mode past /\ gztell_cells psegsAUS m' p mode past pos skip /\ gzerror_cells psegsAUS m' p mode err msg0.
  Proof.
    intros m m' p mode past pos skip err msg0 id k B SZ (P0 & P1 & MO & PA & PO & SK & CP & CM & CA & CS)
      (_ & _ & _ & ER & MR & _ & CE & CG) KP.
    assert (X : forall a cs, rw_cells psegsAUS m a cs -> p <= a -> a+Z.of_nat (cells_size cs) <= p+248 -> rw_cells psegsAUS m' a cs).
    { intros a cs C A E. eapply A_serKeptA.ser_keep_cellsA; [exact C|exact KP|]. intros x Hx.
      eapply (A_serKeptA.ser_kept_blk LB win (ABase.HB id p k)); [exact B|cbn [ABase.ab_addr ABase.ab_size]; lia]. }
    unfold gzeof_cells,gztell_cells,gzerror_cells. repeat first [assumption|solve [eapply X; [eassumption|lia|cbn;lia]]|split].
  Qed.

  Local Lemma gz_err_shadow : forall m, f mod 64 = 0 -> rw_cells psegsAUS m (q+24) [C1 (Z_to_bv 8 4)] ->
    shz psegsAUS m (f+192) 4.
  Proof.
    intros m F8 B. assert (E : shadow_of (f+192) = q+24) by (unfold q; rewrite !ShzArithA.shadow_of_div; Z.div_mod_to_equations; lia).
    assert (N : nshz (f+192) 4 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. replace ((f+192+4-1)/8 - (f+192)/8+1) with 1 by (Z.div_mod_to_equations; lia). reflexivity. }
    exists 4. split; [unfold shz_last_ok; right; split; Z.div_mod_to_equations; lia|]. unfold shz_bytes. rewrite E,N. exact (rw_cells_bytes_at _ _ _ _ B).
  Qed.

  Local Lemma gz_string_current : forall m m' s r str sl,
    gz_scalar_preSAU AI L st BL RNG S QS sp lo W s m' -> 8352 <= W ->
    AHEAPa L RNG st BL m -> A_serKeptA.ser_keepA LB win m m' -> wmono psegsAUS m m' ->
    A_serKeptA.ser_inblkA LB r (Z.of_nat (length str)+1) ->
    (r+Z.of_nat (length str)+1+Z.of_nat (length sl) <= AddrAUS.img_hi \/ AddrAUS.img_hi <= r) ->
    bytes_at psegsAUS m r (str ++ Z_to_bv 8 0 :: sl) ->
    A_serStrA.strlen_okA RNG m (sp-32) r str sl ->
    exists sl', length sl' = length sl /\ bytes_at psegsAUS m' r (str ++ [Z_to_bv 8 0]) /\
      A_serStrA.strlen_okA RNG m' (sp-32) r str sl'.
  Proof.
    intros m m' s r str sl (S8 & SH & S47 & E & SS & SP32 & IMG & LA & ROOM & W0 & W32 & SPH & ST & MI & BASE & UAR & UG & HA' & BK & FK & TOP & SZ & FREE & ZS & SC & RST & RI & _) WMIN HA KP WM INB IMAGE B
      (RD & NN & SL & R0 & RH & SHZ & AW & RTC & RRS & _ & HL & _ & _ & _ & SEP & RIMG & RSK & RP & RW).
    pose proof (A_serKeptA.ser_keep_munchA _ _ _ _ KP) as MU.
    assert (LI : lo <= sp) by lia.
    assert (IM : forall a n, 0 <= a -> a+n <= AddrAUS.img_hi -> disjoint_from win a n).
    { intros a n A AH. unfold win,A_vnvA.vnv_entW. cbn [app disjoint_from].
      unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,HIGHMEM_LO in *. pose proof (@ATOP_lo rc) as AL.
      rewrite !ShzArithA.shadow_of_div. unfold SHB,AFake_iface.FAKESZ in *. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    change (bytes_at psegsAUS m r (str ++ [Z_to_bv 8 0] ++ sl)) in B. rewrite app_assoc in B. apply bytes_at_app in B as [DATA PAD].
    rewrite length_app in PAD; cbn [length] in PAD.
    assert (E0 : r + Z.of_nat (length str + 1) = r + Z.of_nat (length str) + 1) by lia. rewrite E0 in PAD.
    assert (DAT : bytes_at psegsAUS m' r (str ++ [Z_to_bv 8 0])).
    { eapply A_serKeptA.ser_keep_bytesA; [exact DATA|exact KP|]. intros i HX. rewrite length_app in HX; cbn [length] in HX.
      eapply (A_serKeptA.ser_inblk_keptA L LB S lo sp r (Z.of_nat (length str)+1)); try eassumption; lia. }
    assert (P : exists sl', bytes_at psegsAUS m' (r + Z.of_nat (length str)+1) sl' /\ length sl' = length sl).
    { destruct IMAGE as [IMG0|IMG0].
      - exists sl. split; [|reflexivity]. eapply bytes_at_transport; [exact PAD|exact MU|apply IM;lia].
      - eapply gz_padding; [lia|exact PAD|exact WM]. }
    destruct P as (sl' & PD & LEN). exists sl'. split; [exact LEN|]. split; [exact DAT|].
    unfold A_serStrA.strlen_okA. split.
    { apply gz_read_string. change (bytes_at psegsAUS m' r (str ++ [Z_to_bv 8 0] ++ sl')). rewrite app_assoc.
      apply bytes_at_app; split; [exact DAT|]. rewrite length_app; cbn [length]; rewrite E0. exact PD. }
    rewrite LEN. split; [exact NN|]. split; [exact SL|]. split; [exact R0|]. split; [exact RH|].
    split; [eapply (A_serKeptA.ser_inblk_shzA AI L RNG st LB BL S lo sp r (Z.of_nat (length str)+1) m m'); try eassumption; first [lia|intros;right;assumption]|].
    split; [eapply A_uwbodyFS.asan_win_wmono; eassumption|].
    split; [eapply RtCellsHeapA.rt_cellsA_heap; eassumption|].
    split.
    { destruct RRS as (R1 & R2 & R3). unfold CalleeI6a.rt_real_slots.
      split; [eapply A_minvA.cell_munchA; [exact MU|apply IM;vm_compute;easy|vm_compute;easy|vm_compute;easy|exact R1]|].
      split; [eapply A_minvA.cell_munchA; [exact MU|apply IM;vm_compute;easy|vm_compute;easy|vm_compute;easy|exact R2]|].
      eapply rw_cells_transport; [exact R3|exact MU|exact WM|apply IM;vm_compute;easy]. }
    split; [exact MI|]. split; [exact HL|]. split; [lia|]. split.
    { unfold stk_shz0 in SZ |- *. apply (ShadowKitA.shz0_sub psegsAUS m' (sp-W) W); try exact SZ; unfold Callee6a.AM_STK; Z.div_mod_to_equations; lia. }
    split; [eapply (ZdDeflRepA.mapped_of_stkA m' lo sp); [exact ST|unfold Callee6a.AM_STK;lia|lia|exact IMG]|].
    exact (conj SEP (conj RIMG (conj RSK (conj RP RW)))).
  Qed.

  Local Lemma gz_ranges_client : forall a b,
    f mod 64 = 0 -> (ATOP+4096 <= a /\ b <= 2^47) \/ (f <= a /\ b <= f+512) \/ (q <= a /\ b <= q+64) ->
    AMalloc_iface.aclient_range (AMalloc_iface.aci AI) BL (ATOP+4096) a (b-a).
  Proof.
    intros a b F64 [ST|[F|Q]].
    - left;left;lia.
    - right;left;exists (fb f);split;[left;reflexivity|]. change (f <= a /\ a+(b-a) <= f+512). lia.
    - right;right;right;right;exists 3,f,(AFake_iface.fk_fsize 3);split;[left;reflexivity|].
      change (f <= 8*(a-SHB) /\ 8*(a-SHB)+8*(b-a) <= f+512).
      unfold q in Q. rewrite ShzArithA.shadow_of_div in Q. Z.div_mod_to_equations; lia.
  Qed.

  Local Lemma gz_rebuild : forall D m m' s s',
    gz_scalar_preSAU AI L st BL RNG S QS sp lo W s m ->
    munch D m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> A_serU32A.scellsA m' S s' ->
    Forall (fun iv : Z*Z => AMalloc_iface.aclient_range (AMalloc_iface.aci AI) BL (ATOP+4096) (fst iv) (snd iv-fst iv)) D ->
    disjoint_from D A_SHGOT 8 -> disjoint_from D A_SHVAR 8 -> disjoint_from D A_UAR 4 -> disjoint_from D RtCellsA.A_UARGOT 8 ->
    disjoint_from D (shadow_of (sp-W)) (Z.of_nat (nshz (sp-W) W)) -> disjoint_from D QS 3 ->
    gz_scalar_preSAU AI L st BL RNG S QS sp lo W s' m'.
  Proof.
    intros D m m' s s' (S8 & SH & S47 & E & SS & SP32 & IMG & LA & ROOM & W0 & W32 & SPH & ST & MI & [BG BV] & UAR & UG & HA & BK & FK & TOP & SZ & FREE & ZS & SC & RST & RI & RFK & RS & RQS) MU WM MI' SC' C G V U UG' DZ DS.
    assert (BASE : shbase_ok psegsAUS m') by (split; eapply rw_cells_transport; eassumption).
    assert (UA : uar_on psegsAUS m') by (unfold uar_on in UAR |- *; eapply rw_cells_transport; eassumption).
    assert (UG1 : rw_cells psegsAUS m' RtCellsA.A_UARGOT [C8 (wz A_UAR)]) by (eapply rw_cells_transport; eassumption).
    assert (SZ1 : stk_shz0 psegsAUS m' sp W).
    { unfold stk_shz0 in SZ |- *. eapply A_serU32AW.u32_shz0_munch; [exact SZ|exact MU|intros x Hx;exact (disjoint_outside _ _ _ x DZ Hx)]. }
    assert (ZS1 : bytes_at psegsAUS m' QS (repeat (Z_to_bv 8 0) 3)) by (eapply bytes_at_transport; eassumption).
    assert (HA1 : AHEAPa L RNG st BL m') by (eapply gz_heap_small; eassumption).
    assert (ST1 : stk psegsAUS m' lo sp) by (eapply A_serStrAW.stk_wmonoS; eassumption).
    unfold gz_scalar_preSAU. repeat (split; [assumption|]); assumption.
  Qed.

  Definition gz_kind_tailSAU (sav : list cell) (hdr gp : word) (F : bvmap 5 word) (fc : bv 32)
      (s : list Z) (m : mem) (ms : machine_state) :=
    exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) (mf : mem),
      ms = MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 (wz SPF) (wz sp) a0 a1 a2 a3 a4 a5 a6 a7 (wz q) (wz f)
                   (wz 0) s5 s6 s7 s8 (wz f) s10 s11 t3 t4 t5 t6) F (wz A_serfrSAU.A_SER_TAIL) fc None mf (seg_rom psegsAUS)
      /\ gz_scalar_preSAU AI L st BL RNG S QS sp lo W s mf /\ A_serKeptA.ser_keepA LB win m mf /\ wmono psegsAUS m mf
      /\ rw_cells psegsAUS mf f [C8 hdr] /\ rw_cells psegsAUS mf (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]
      /\ rw_cells psegsAUS mf (AFake_iface.fflag L 3 f) [C1 (Z_to_bv 8 1)]
      /\ rw_cells psegsAUS mf (SPF + -104) sav /\ MemRel.mapped mf q 64.

  Local Lemma gz_call_keeps : forall m0 m m', A_serKeptA.ser_keepA LB win m0 m ->
    munch win m m' -> FrameA.fk_keep BL m m' -> A_serKeptA.ser_keepA LB win m0 m'.
  Proof. intros. eapply A_serKeptA.ser_keep_callA; [eassumption|eassumption|eassumption|auto|intros;right;assumption]. Qed.

  Local Lemma gz_call_cells : forall m m' a cs,
    rw_cells psegsAUS m a cs -> munch win m m' -> FrameA.fk_keep BL m m' ->
    (forall x, a <= x < a + Z.of_nat (cells_size cs) -> A_serKeptA.ser_keptA BL win x) ->
    rw_cells psegsAUS m' a cs.
  Proof. intros; eapply A_serKeptA.ser_kept_cells; eassumption. Qed.
  Local Definition gz_geom_data :=
    (f+512 <= SHB \/ HIGHMEM_LO <= f) /\ (SHB <= q /\ q+64 <= HIGHMEM_LO) /\ (q+64 <= f \/ f+512 <= q) /\
    AddrAUS.img_hi <= f /\ f+512 <= ATOP /\ (0 < AddrAUS.img_hi < SHB) /\ HIGHMEM_LO <= ATOP /\ ATOP+4096 <= lo /\
    lo+W <= sp /\ 8352 <= W /\ sp <= 2^47 /\ sp+160 = SPF /\ SPF <= S /\ S+20 <= 2^47 /\ HIGHMEM_LO <= S /\ sp <= S /\
    (A_SHGOT+8 <= AddrAUS.img_hi /\ A_SHVAR+8 <= AddrAUS.img_hi /\ A_UAR+4 <= AddrAUS.img_hi /\ RtCellsA.A_UARGOT+8 <= AddrAUS.img_hi) /\
    q+64 <= shadow_of (sp-W) /\ (SHB <= shadow_of (sp-W) /\ shadow_of (sp-W)+Z.of_nat (nshz (sp-W) W) <= HIGHMEM_LO) /\
    (q+64 <= QS /\ SHB <= QS /\ QS+3 <= HIGHMEM_LO).
  Local Ltac gz_geometry := match goal with G : gz_geom_data |- _ => clear - G; unfold gz_geom_data in G; repeat split;try exact I;lia end.
  Local Ltac gz_disjoint := cbn [app disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; match goal with V : Z.of_nat (cells_size _) = 104 |- _ => rewrite ?V end; gz_geometry.
  Local Ltac gz_client := repeat (apply Forall_cons; [cbn [fst snd];apply gz_ranges_client;[assumption|gz_geometry]|]);apply Forall_nil.

  Lemma ser_gz_kind_SAU : forall (p n mode past pos skip err msg0 : Z) id k (str slack : list byte) (s : list Z)
      (m : mem) (F : bvmap 5 word) (fc : bv 32) (hdr : word) (sav : list cell)
      (tag b10 b24 : byte) (err0 ra gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s10 t3 t4 t5 t6 : word),
    let r := gzerror_ret AddrAUS.d_gzlib____str__1 AddrAUS.d_gzlib____str__2 p mode err msg0 in
    gz_scalar_preSAU AI L st BL RNG S QS sp lo W [] m ->
    8352 <= W -> SPF <= S -> ATOP + 4096 <= lo -> f mod 64 = 0 ->
    ABase.al_fake L <= f -> f+512 <= ABase.al_fake L + AFake_iface.FAKESZ ->
    rng RNG f 512 -> rng RNG q 64 ->
    rw_cells psegsAUS m f [C8 hdr] -> rw_cells psegsAUS m (f+504) [C8 (wz (AFake_iface.fflag L 3 f))] ->
    rw_cells psegsAUS m (SPF + -104) sav -> Z.of_nat (cells_size sav) = 104 -> MemRel.mapped m q 64 ->
    rw_cells psegsAUS m (f+80) [C1 tag] -> rw_cells psegsAUS m (f+192) [C4 err0] ->
    rw_cells psegsAUS m (q+10) [C1 b10] -> rw_cells psegsAUS m (q+24) [C1 b24] ->
    In (ABase.HB id p k) LB -> 248 <= k -> gz_blkA m p -> gz_fpA RNG p ->
    gz_mode_ok mode = true -> gztell_cells psegsAUS m p mode past pos skip -> gzerror_cells psegsAUS m p mode err msg0 ->
    pos+skip <= GzBoundS.GZ_OFF_MAX -> -2^63 < pos+skip ->
    0 < r < 2^64 -> r+Z.of_nat (length str)+1+Z.of_nat (length slack) <= lo ->
    (r+Z.of_nat (length str)+1+Z.of_nat (length slack) <= SHB \/ HIGHMEM_LO <= r) ->
    (r+Z.of_nat (length str)+1+Z.of_nat (length slack) <= AddrAUS.img_hi \/ AddrAUS.img_hi <= r) ->
    A_serKeptA.ser_inblkA LB r (Z.of_nat (length str)+1) ->
    bytes_at psegsAUS m r (str ++ Z_to_bv 8 0 :: slack) -> A_serStrA.strlen_okA RNG m (sp-32) r str slack ->
    s = DslState.ser_tag 71 ++ DslState.ser_u32 n ++ DslState.ser_i64 (gzeof_val p mode past) ++
        DslState.ser_i64 (gztell_val p mode past pos skip) ++ DslState.ser_i64 err ++
        DslState.ser_str (if r =? 0 then None else Some (map bv_unsigned str)) ->
    evtF psegsAUS RNG (gz_kind_tailSAU sav hdr gp F fc s m)
      (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 (wz SPF) (wz sp) (wz 5) a1 a2 a3 a4 a5 a6 a7
               (wz q) (wz f) (wz S) (wz p) (wz n) (wz 4) s8 (wz f) s10 (wz SHB) t3 t4 t5 t6)
          F (wz A_serfrSAU.A_SER_DISP) fc None m (seg_rom psegsAUS)).
  Proof.
    intros p n mode past pos skip err msg0 id k str slack s m F fc hdr sav tag b10 b24 err0 ra gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s10 t3 t4 t5 t6 r
      PRE WMIN SPS LA0 F64 FB0 FBE RF RQ H0 T0 V0 VS MAP TAG ERR B10 B24 HB NK (P8 & _ & PR) GFP MODE TC EC BPOS LPos RR RLO RAPP RIMG INSTR BSTR SOK ->.
    pose proof TC as (_ & _ & _ & PAST & _). pose proof EC as (_ & _ & _ & ERANGE & _).
    assert (EOF32 : -2^31 <= gzeof_val p mode past < 2^31).
    { unfold gzeof_val;repeat match goal with |- context [if ?b then _ else _] => destruct b end; first [exact PAST|lia]. }
    rewrite <- (gz_word_stream_modelSAU n (gzeof_val p mode past) (gztell_val p mode past pos skip) err r str EOF32 ERANGE).
    pose proof PRE as (S8 & SH & S47 & EQS & SP_S & SP32 & IMG & LA & ROOM & W0 & W32 & SPH & ST & MI & BASE & UA & UG & HA & BK & FKR & TOP & SZ & FREE & ZS & SC & RST & RI & RFK & RS & RQS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (ABF : ABase.ablk f (f+512)) by exact (BK (fb f) (or_introl eq_refl)).
    pose proof (ABase.ablk_lin _ _ ABF) as (FI & F0 & FAT & FH).
    assert (FZ : f+512 <= SHB \/ HIGHMEM_LO <= f) by (clear - ABF;unfold ABase.ablk,ABase.KLS,SHB,HIGHMEM_LO in *;lia).
    assert (QZ : SHB <= q /\ q+64 <= HIGHMEM_LO) by (unfold q; rewrite ShzArithA.shadow_of_div; clear - F0 FH; unfold SHB,HIGHMEM_LO;Z.div_mod_to_equations;lia).
    assert (Iband : 0 < AddrAUS.img_hi < SHB) by (vm_compute;easy).
    assert (Gtop : HIGHMEM_LO <= ATOP) by (clear - AL; unfold HIGHMEM_LO;lia).
    assert (F8 : f mod 8 = 0) by (clear - F64; Z.div_mod_to_equations;lia).
    assert (SP : 0 <= sp < 2^64) by lia.
    assert (SUBSP : sp+160 = SPF) by (unfold sp;lia).
    assert (Rstk : rng RNG lo (sp-lo)) by (eapply rng_sub; [exact RST|lia|lia]).
    assert (QE : q+64 <= shadow_of (sp-W)) by (unfold q; rewrite !ShzArithA.shadow_of_div; clear - F64 FAT LA ROOM;Z.div_mod_to_equations;lia).
    assert (SW : SHB <= shadow_of (sp-W) /\ shadow_of (sp-W)+Z.of_nat (nshz (sp-W) W) <= HIGHMEM_LO).
    { rewrite ShzArithA.nshz_val by lia. rewrite !ShzArithA.shadow_of_div. unfold HIGHMEM_LO,SHB in *. clear - SPH WMIN LA ROOM AL;Z.div_mod_to_equations;lia. }
    assert (QSS : q+64 <= QS /\ SHB <= QS /\ QS+3 <= HIGHMEM_LO).
    { unfold q,QS; rewrite !ShzArithA.shadow_of_div. clear - S47 SH F64 FAT S8 LA ROOM WMIN SP_S. unfold SHB,HIGHMEM_LO in *;Z.div_mod_to_equations;lia. }
    assert (QSEP : q+64 <= f \/ f+512 <= q) by lia.
    assert (Gimg : A_SHGOT+8 <= AddrAUS.img_hi /\ A_SHVAR+8 <= AddrAUS.img_hi /\ A_UAR+4 <= AddrAUS.img_hi /\ RtCellsA.A_UARGOT+8 <= AddrAUS.img_hi) by (vm_compute;easy).
    assert (R288 : rng RNG f 288) by (eapply rng_sub;[exact RF|lia|lia]).
    assert (R36 : rng RNG q 36) by (eapply rng_sub;[exact RQ|lia|lia]).
    assert (R10 : rng RNG (q+10) 1) by (eapply rng_sub;[exact RQ|lia|lia]).
    assert (R24 : rng RNG (q+24) 1) by (eapply rng_sub;[exact RQ|lia|lia]).
    assert (R192 : rng RNG (f+192) 4) by (eapply rng_sub;[exact RF|lia|lia]).
    pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA (or_intror HB)) as BP. change (AddrAUS.img_hi <= p /\ 0 <= k /\ p+k <= ATOP) in BP.
    pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ (fb f) (ABase.HB id p k) HA (or_introl eq_refl) (or_intror HB) ltac:(discriminate)) as DP.
    change (f+512 <= p \/ p+k <= f) in DP.
    assert (STORES : gzerror_stores p mode (f+192) = true).
    { unfold gzerror_stores. replace (p =? 0) with false by (symmetry;apply Z.eqb_neq;lia).
      replace (f+192 =? 0) with false by (symmetry;apply Z.eqb_neq;lia). rewrite MODE. reflexivity. }
    assert (NS : nshz (f+192) 4 = 1%nat).
    { unfold nshz;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8. replace ((f+192+4-1)/8 - (f+192)/8+1) with 1 by (clear - F64;Z.div_mod_to_equations;lia). reflexivity. }
    assert (Q192 : shadow_of (f+192) = q+24) by (unfold q;rewrite !ShzArithA.shadow_of_div;clear - F64;Z.div_mod_to_equations;lia).
    assert (A192 : amem_rng (f+192) 4) by (unfold amem_rng;clear - FZ FH F0;unfold HIGHMEM_LO,SHB in *;lia).
    pose proof (gz_small_out m PRE F64 FB0 FBE) as OUT.
    assert (SVW : disjoint_from win (SPF + -104) 104).
    { unfold win,A_vnvA.vnv_entW; cbn [app disjoint_from].
      pose proof (AMalloc_iface.AI_layout AI _ _ _ _ _ HA) as (_ & _ & _ & _ & _ & _ & FI2 & FE2).
      clear - SUBSP LA0 ROOM WMIN SPH SPS FKR AL FE2. unfold AFake_iface.FAKESZ,ABase.ablk,ABase.KLS,ABase.AIMG_HI in *.
      rewrite !ShzArithA.shadow_of_div. unfold SHB. repeat split;try exact I;Z.div_mod_to_equations;lia. }
    assert (FSH : forall x, q <= x < q+64 -> A_serKeptA.ser_keptA BL win x).
    { intros x X. eapply (A_serKeptA.ser_kept_fshr BL win 3 f (AFake_iface.fk_fsize 3) 64); [left;reflexivity|exact F8|reflexivity|exact X]. }
    assert (FD : forall x, f <= x < f+512 -> A_serKeptA.ser_keptA BL win x).
    { intros; eapply (A_serKeptA.ser_kept_blk BL win (fb f));[left;reflexivity|assumption]. }
    pose proof (A_serKeptA.ser_keep_refl LB win m) as K0. pose proof (wmono_refl psegsAUS m) as WM0.
    assert (GEO : gz_geom_data).
    { unfold gz_geom_data;repeat (split;[assumption|]);assumption. }
    assert (SC0 : rw_cells psegsAUS m S [C8 (wz (DslBytes.fnv64 []));C8 (wz (Prelim.zlength ([] : list Z)));C4 (wz 0)]).
    { unfold A_serU32A.scellsA in SC. rewrite firstn_nil in SC. exact SC. }
    unfold A_serfrSAU.A_SER_DISP. eapply evtF_cut; [eapply ser_gz_dispatchSAU; eassumption|]. intros ms (d & ->).
    eapply evtF_cut.
    { eapply (ser_gz_tag_returnSAU RNG sp S lo f q 0 [] m tag b10 b24 err0); try (exact SC0); try eassumption;
        try first [reflexivity|solve [change (0 <= 0 <= 4194304);lia]|solve [lia]|solve [cbn [disjoint_from];repeat split;try exact I;lia]|gz_disjoint]. }
    intros ms (mt & Mtag & Wtag & ONE & FOUR & ERRt & GPt & POST).
    destruct POST as (b1 & b5 & b6 & b7 & c10 & c11 & c12 & c13 & c14 & c15 & c16 & c17 & b28 & b29 & b30 & b31 & mb & -> & Mb & Wb & MIb & SCb & _ & STb & BASEb & ZSb & _).
    rewrite (ret_pc_even (addr! (AddrAUS.f_dsl_serialize+0x6a8))) by (vm_compute;easy).
    assert (SC71 : A_serU32A.scellsA mb S [71]).
    { unfold A_serbytesF.ser_cellsF in SCb. destruct SCb as [[_ C]|(j & J & E & _)];[|change (0+j = 4194304) in E;lia].
      unfold A_serU32A.scellsA. rewrite firstn_all2; [exact C|change (1 <= Z.to_nat 4194304)%nat;lia]. }
    assert (Ht : rw_cells psegsAUS mt f [C8 hdr]) by (eapply rw_cells_transport; [exact H0|exact Mtag|exact Wtag|gz_disjoint]).
    assert (Tt : rw_cells psegsAUS mt (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]) by (eapply rw_cells_transport; [exact T0|exact Mtag|exact Wtag|gz_disjoint]).
    assert (Vt : rw_cells psegsAUS mt (SPF + -104) sav) by (eapply rw_cells_transport; [exact V0|exact Mtag|exact Wtag|gz_disjoint]).
    assert (Kt : A_serKeptA.ser_keepA LB win m mt).
    { eapply A_serKeptA.ser_keep_stepA; [exact K0|exact Mtag|]. intros x X KX. pose proof (OUT x X KX) as O.
      unfold small in O; cbn [outside] in O |- *. clear - O;repeat split;try exact I;lia. }
    pose proof (wmono_trans psegsAUS m m mt WM0 Wtag) as WMt.
    assert (Hb : rw_cells psegsAUS mb f [C8 hdr]) by (eapply rw_cells_transport; [exact Ht|exact Mb|exact Wb|gz_disjoint]).
    assert (Tb : rw_cells psegsAUS mb (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]) by (eapply rw_cells_transport; [exact Tt|exact Mb|exact Wb|gz_disjoint]).
    assert (Vb : rw_cells psegsAUS mb (SPF + -104) sav) by (eapply rw_cells_transport; [exact Vt|exact Mb|exact Wb|gz_disjoint]).
    assert (Bb : rw_cells psegsAUS mb (q+24) [C1 (Z_to_bv 8 4)]) by (eapply rw_cells_transport; [exact FOUR|exact Mb|exact Wb|gz_disjoint]).
    assert (Erb : rw_cells psegsAUS mb (f+192) [C4 (wz 0)]) by (eapply rw_cells_transport; [exact ERRt|exact Mb|exact Wb|gz_disjoint]).
    assert (Kb : A_serKeptA.ser_keepA LB win m mb).
    { eapply A_serKeptA.ser_keep_stepA; [exact Kt|exact Mb|]. intros x X KX. pose proof (OUT x X KX) as O.
      unfold small in O; cbn [outside] in O |- *. clear - O;repeat split;try exact I;lia. }
    pose proof (wmono_trans psegsAUS m mt mb WMt Wb) as WMb.
    assert (ONEb : rw_cells psegsAUS mb (q+10) [C1 (Z_to_bv 8 1)]) by (eapply rw_cells_transport;[exact ONE|exact Mb|exact Wb|gz_disjoint]).
    assert (Mtb : munch ([(q+24,q+25);(f+192,f+196);(q+10,q+11);(f+80,f+81)]++[(S,S+20);(sp-16,sp)]) m mb).
    { eapply A_vnvA.vnv_munch_trans;[exact Mtag|exact Mb|intros x Hx;exact (A_vnvA.vnv_outside_app _ _ _ Hx)]. }
    assert (Pb : gz_scalar_preSAU AI L st BL RNG S QS sp lo W [71] mb).
    { eapply gz_rebuild;[exact PRE|exact Mtb|exact WMb|exact MIb|exact SC71|gz_client| | | | | | ]. all: gz_disjoint. }
    eapply (ser_gz_length_returnSAU AI HSM0 FREL FFLAG L st BL RNG S QS sp lo W [71] mb f q n (AFake_iface.fk_fsize 3) (Z_to_bv 8 1));
      [exact Pb|lia|lia|exact ONEb|exact R10|reflexivity|exact F8|change (88 <= 512);lia|left;reflexivity| | | | | | | | ]; try solve [gz_disjoint].
    intros ml Ml Wl POISON.
    assert (Hl : rw_cells psegsAUS ml f [C8 hdr]) by (eapply rw_cells_transport; [exact Hb|exact Ml|exact Wl|gz_disjoint]).
    assert (Tl : rw_cells psegsAUS ml (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]) by (eapply rw_cells_transport; [exact Tb|exact Ml|exact Wl|gz_disjoint]).
    assert (Vl : rw_cells psegsAUS ml (SPF + -104) sav) by (eapply rw_cells_transport; [exact Vb|exact Ml|exact Wl|gz_disjoint]).
    assert (Bl : rw_cells psegsAUS ml (q+24) [C1 (Z_to_bv 8 4)]) by (eapply rw_cells_transport; [exact Bb|exact Ml|exact Wl|gz_disjoint]).
    assert (Erl : rw_cells psegsAUS ml (f+192) [C4 (wz 0)]) by (eapply rw_cells_transport; [exact Erb|exact Ml|exact Wl|gz_disjoint]).
    assert (Kl : A_serKeptA.ser_keepA LB win m ml).
    { eapply A_serKeptA.ser_keep_stepA; [exact Kb|exact Ml|]. intros x X KX. pose proof (OUT x X KX) as O.
      unfold small in O; cbn [outside] in O |- *. clear - O;repeat split;try exact I;lia. }
    pose proof (wmono_trans psegsAUS m mb ml WMb Wl) as WMl.
    unfold gz_scalar_contSAU.
    intros mn u1_5 u1_6 u1_7 u1_10 u1_11 u1_12 u1_13 u1_14 u1_15 u1_16 u1_17 u1_28 u1_29 u1_30 u1_31 Mn Wn FKn MIn STn BASEn UAn UGn HAn SZn ZSn SCn GPn.
    rewrite ret_pc_even by (vm_compute;easy).
    lazymatch type of SCn with A_serU32A.scellsA _ _ ?stamped =>
      assert (Pn : gz_scalar_preSAU AI L st BL RNG S QS sp lo W stamped mn) end.
    { unfold gz_scalar_preSAU;repeat (split;[eassumption|]); eassumption. }
    assert (Kn : A_serKeptA.ser_keepA LB win m mn).
    { eapply gz_call_keeps; [exact Kl|exact Mn|exact FKn]. }
    pose proof (wmono_trans psegsAUS m ml mn WMl Wn) as WMn.
    assert (Hn : rw_cells psegsAUS mn f [C8 hdr]).
    { eapply gz_call_cells;[exact Hl|exact Mn|exact FKn|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Tn : rw_cells psegsAUS mn (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]).
    { eapply gz_call_cells;[exact Tl|exact Mn|exact FKn|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Vn : rw_cells psegsAUS mn (SPF + -104) sav).
    { eapply gz_call_cells;[exact Vl|exact Mn|exact FKn|intros x X;left;eapply disjoint_outside;[exact SVW|rewrite <- VS;assumption]]. }
    assert (Bn : rw_cells psegsAUS mn (q+24) [C1 (Z_to_bv 8 4)]).
    { eapply gz_call_cells;[exact Bl|exact Mn|exact FKn|intros x X;apply FSH;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Ern : rw_cells psegsAUS mn (f+192) [C4 (wz 0)]).
    { eapply gz_call_cells;[exact Erl|exact Mn|exact FKn|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    destruct (gz_call_queries m mn p mode past pos skip err msg0 id k HB NK TC EC Kn) as (Eofe & Telle & Erre).
    pose proof (gz_hblk mn p id k HAn HB P8 NK PR) as GBe.
    eapply (ser_gz_eof_returnSAU RNG _ p mode past lo); rewrite ?unsigned_lit by lia;
      [exact MIn|exact STn|lia|exact LA|exact Rstk|exact RI|right;repeat first [assumption|solve [left;lia]|split]|].
    intros me ve_0 ve_1 ve_2 Me We MIe STe GPe. rewrite ?unsigned_lit in Me, STe by lia. rewrite ret_pc_even by (vm_compute;easy).
    assert (He : rw_cells psegsAUS me f [C8 hdr]) by (eapply rw_cells_transport; [exact Hn|exact Me|exact We|gz_disjoint]).
    assert (Te : rw_cells psegsAUS me (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]) by (eapply rw_cells_transport; [exact Tn|exact Me|exact We|gz_disjoint]).
    assert (Ve : rw_cells psegsAUS me (SPF + -104) sav) by (eapply rw_cells_transport; [exact Vn|exact Me|exact We|gz_disjoint]).
    assert (Be : rw_cells psegsAUS me (q+24) [C1 (Z_to_bv 8 4)]) by (eapply rw_cells_transport; [exact Bn|exact Me|exact We|gz_disjoint]).
    assert (Ere : rw_cells psegsAUS me (f+192) [C4 (wz 0)]) by (eapply rw_cells_transport; [exact Ern|exact Me|exact We|gz_disjoint]).
    assert (Ke : A_serKeptA.ser_keepA LB win m me).
    { eapply A_serKeptA.ser_keep_stepA; [exact Kn|exact Me|]. intros x X KX. pose proof (OUT x X KX) as O.
      unfold small in O; cbn [outside] in O |- *. clear - O;repeat split;try exact I;lia. }
    pose proof (wmono_trans psegsAUS m mn me WMn We) as WMe.
    lazymatch type of SCn with A_serU32A.scellsA _ _ ?s =>
      assert (SCe : A_serU32A.scellsA me S s) by (unfold A_serU32A.scellsA in SCn |- *;eapply rw_cells_transport;[exact SCn|exact Me|exact We|gz_disjoint]);
      assert (Pe : gz_scalar_preSAU AI L st BL RNG S QS sp lo W s me) end.
    { eapply gz_rebuild;[exact Pn|exact Me|exact We|exact MIe|exact SCe|gz_client| | | | | | ]. all: gz_disjoint. }
    eapply (ser_gz_eof_low_returnSAU AI HSM0 FREL FFLAG); [exact Pe|].
    unfold gz_scalar_contSAU.
    intros ma u2_5 u2_6 u2_7 u2_10 u2_11 u2_12 u2_13 u2_14 u2_15 u2_16 u2_17 u2_28 u2_29 u2_30 u2_31 Ma Wa FKa MIa STa BASEa UAa UGa HAa SZa ZSa SCa GPa.
    rewrite ret_pc_even by (vm_compute;easy).
    lazymatch type of SCa with A_serU32A.scellsA _ _ ?stamped =>
      assert (Pa : gz_scalar_preSAU AI L st BL RNG S QS sp lo W stamped ma) end.
    { unfold gz_scalar_preSAU;repeat (split;[eassumption|]); eassumption. }
    assert (Ka : A_serKeptA.ser_keepA LB win m ma).
    { eapply gz_call_keeps; [exact Ke|exact Ma|exact FKa]. }
    pose proof (wmono_trans psegsAUS m me ma WMe Wa) as WMa.
    assert (Ha : rw_cells psegsAUS ma f [C8 hdr]).
    { eapply gz_call_cells;[exact He|exact Ma|exact FKa|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Ta : rw_cells psegsAUS ma (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]).
    { eapply gz_call_cells;[exact Te|exact Ma|exact FKa|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Va : rw_cells psegsAUS ma (SPF + -104) sav).
    { eapply gz_call_cells;[exact Ve|exact Ma|exact FKa|intros x X;left;eapply disjoint_outside;[exact SVW|rewrite <- VS;assumption]]. }
    assert (Ba : rw_cells psegsAUS ma (q+24) [C1 (Z_to_bv 8 4)]).
    { eapply gz_call_cells;[exact Be|exact Ma|exact FKa|intros x X;apply FSH;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Era : rw_cells psegsAUS ma (f+192) [C4 (wz 0)]).
    { eapply gz_call_cells;[exact Ere|exact Ma|exact FKa|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    eapply (ser_gz_eof_high_returnSAU AI HSM0 FREL FFLAG); [exact Pa|].
    unfold gz_scalar_contSAU.
    intros mb2 u3_5 u3_6 u3_7 u3_10 u3_11 u3_12 u3_13 u3_14 u3_15 u3_16 u3_17 u3_28 u3_29 u3_30 u3_31 Mb2 Wb2 FKb2 MIb2 STb2 BASEb2 UAb2 UGb2 HAb2 SZb2 ZSb2 SCb2 GPb2.
    rewrite ret_pc_even by (vm_compute;easy).
    lazymatch type of SCb2 with A_serU32A.scellsA _ _ ?stamped =>
      assert (Pb2 : gz_scalar_preSAU AI L st BL RNG S QS sp lo W stamped mb2) end.
    { unfold gz_scalar_preSAU;repeat (split;[eassumption|]); eassumption. }
    assert (Kb2 : A_serKeptA.ser_keepA LB win m mb2).
    { eapply gz_call_keeps; [exact Ka|exact Mb2|exact FKb2]. }
    pose proof (wmono_trans psegsAUS m ma mb2 WMa Wb2) as WMb2.
    assert (Hb2 : rw_cells psegsAUS mb2 f [C8 hdr]).
    { eapply gz_call_cells;[exact Ha|exact Mb2|exact FKb2|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Tb2 : rw_cells psegsAUS mb2 (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]).
    { eapply gz_call_cells;[exact Ta|exact Mb2|exact FKb2|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Vb2 : rw_cells psegsAUS mb2 (SPF + -104) sav).
    { eapply gz_call_cells;[exact Va|exact Mb2|exact FKb2|intros x X;left;eapply disjoint_outside;[exact SVW|rewrite <- VS;assumption]]. }
    assert (Bb2 : rw_cells psegsAUS mb2 (q+24) [C1 (Z_to_bv 8 4)]).
    { eapply gz_call_cells;[exact Ba|exact Mb2|exact FKb2|intros x X;apply FSH;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Erb2 : rw_cells psegsAUS mb2 (f+192) [C4 (wz 0)]).
    { eapply gz_call_cells;[exact Era|exact Mb2|exact FKb2|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    destruct (gz_call_queries m mb2 p mode past pos skip err msg0 id k HB NK TC EC Kb2) as (Eoft2 & Tellt2 & Errt2).
    pose proof (gz_hblk mb2 p id k HAb2 HB P8 NK PR) as GBt2.
    eapply (ser_gz_tell_returnSAU RNG _ p mode past pos skip lo); rewrite ?unsigned_lit by lia;
      [exact MIb2|exact STb2|lia|exact LA|exact Rstk|exact RI|right;repeat first [assumption|solve [left;lia]|split]|].
    intros mt2 vt2_0 vt2_1 vt2_2 vt2_3 Mt2 Wt2 MIt2 STt2 GPt2. rewrite ?unsigned_lit in Mt2, STt2 by lia. rewrite ret_pc_even by (vm_compute;easy).
    assert (Ht2 : rw_cells psegsAUS mt2 f [C8 hdr]) by (eapply rw_cells_transport; [exact Hb2|exact Mt2|exact Wt2|gz_disjoint]).
    assert (Tt2 : rw_cells psegsAUS mt2 (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]) by (eapply rw_cells_transport; [exact Tb2|exact Mt2|exact Wt2|gz_disjoint]).
    assert (Vt2 : rw_cells psegsAUS mt2 (SPF + -104) sav) by (eapply rw_cells_transport; [exact Vb2|exact Mt2|exact Wt2|gz_disjoint]).
    assert (Bt2 : rw_cells psegsAUS mt2 (q+24) [C1 (Z_to_bv 8 4)]) by (eapply rw_cells_transport; [exact Bb2|exact Mt2|exact Wt2|gz_disjoint]).
    assert (Ert2 : rw_cells psegsAUS mt2 (f+192) [C4 (wz 0)]) by (eapply rw_cells_transport; [exact Erb2|exact Mt2|exact Wt2|gz_disjoint]).
    assert (Kt2 : A_serKeptA.ser_keepA LB win m mt2).
    { eapply A_serKeptA.ser_keep_stepA; [exact Kb2|exact Mt2|]. intros x X KX. pose proof (OUT x X KX) as O.
      unfold small in O; cbn [outside] in O |- *. clear - O;repeat split;try exact I;lia. }
    pose proof (wmono_trans psegsAUS m mb2 mt2 WMb2 Wt2) as WMt2.
    lazymatch type of SCb2 with A_serU32A.scellsA _ _ ?s =>
      assert (SCt2 : A_serU32A.scellsA mt2 S s) by (unfold A_serU32A.scellsA in SCb2 |- *;eapply rw_cells_transport;[exact SCb2|exact Mt2|exact Wt2|gz_disjoint]);
      assert (Pt2 : gz_scalar_preSAU AI L st BL RNG S QS sp lo W s mt2) end.
    { eapply gz_rebuild;[exact Pb2|exact Mt2|exact Wt2|exact MIt2|exact SCt2|gz_client| | | | | | ]. all: gz_disjoint. }
    eapply (ser_gz_tell_low_returnSAU AI HSM0 FREL FFLAG); [exact Pt2|].
    unfold gz_scalar_contSAU.
    intros mc u4_5 u4_6 u4_7 u4_10 u4_11 u4_12 u4_13 u4_14 u4_15 u4_16 u4_17 u4_28 u4_29 u4_30 u4_31 Mc Wc FKc MIc STc BASEc UAc UGc HAc SZc ZSc SCc GPc.
    rewrite ret_pc_even by (vm_compute;easy).
    lazymatch type of SCc with A_serU32A.scellsA _ _ ?stamped =>
      assert (Pc : gz_scalar_preSAU AI L st BL RNG S QS sp lo W stamped mc) end.
    { unfold gz_scalar_preSAU;repeat (split;[eassumption|]); eassumption. }
    assert (Kc : A_serKeptA.ser_keepA LB win m mc).
    { eapply gz_call_keeps; [exact Kt2|exact Mc|exact FKc]. }
    pose proof (wmono_trans psegsAUS m mt2 mc WMt2 Wc) as WMc.
    assert (Hc : rw_cells psegsAUS mc f [C8 hdr]).
    { eapply gz_call_cells;[exact Ht2|exact Mc|exact FKc|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Tc : rw_cells psegsAUS mc (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]).
    { eapply gz_call_cells;[exact Tt2|exact Mc|exact FKc|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Vc : rw_cells psegsAUS mc (SPF + -104) sav).
    { eapply gz_call_cells;[exact Vt2|exact Mc|exact FKc|intros x X;left;eapply disjoint_outside;[exact SVW|rewrite <- VS;assumption]]. }
    assert (Bc : rw_cells psegsAUS mc (q+24) [C1 (Z_to_bv 8 4)]).
    { eapply gz_call_cells;[exact Bt2|exact Mc|exact FKc|intros x X;apply FSH;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Erc : rw_cells psegsAUS mc (f+192) [C4 (wz 0)]).
    { eapply gz_call_cells;[exact Ert2|exact Mc|exact FKc|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    eapply (ser_gz_tell_high_returnSAU AI HSM0 FREL FFLAG); [exact Pc|].
    unfold gz_scalar_contSAU.
    intros md2 u5_5 u5_6 u5_7 u5_10 u5_11 u5_12 u5_13 u5_14 u5_15 u5_16 u5_17 u5_28 u5_29 u5_30 u5_31 Md2 Wd2 FKd2 MId2 STd2 BASEd2 UAd2 UGd2 HAd2 SZd2 ZSd2 SCd2 GPd2.
    rewrite ret_pc_even by (vm_compute;easy).
    lazymatch type of SCd2 with A_serU32A.scellsA _ _ ?stamped =>
      assert (Pd2 : gz_scalar_preSAU AI L st BL RNG S QS sp lo W stamped md2) end.
    { unfold gz_scalar_preSAU;repeat (split;[eassumption|]); eassumption. }
    assert (Kd2 : A_serKeptA.ser_keepA LB win m md2).
    { eapply gz_call_keeps; [exact Kc|exact Md2|exact FKd2]. }
    pose proof (wmono_trans psegsAUS m mc md2 WMc Wd2) as WMd2.
    assert (Hd2 : rw_cells psegsAUS md2 f [C8 hdr]).
    { eapply gz_call_cells;[exact Hc|exact Md2|exact FKd2|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Td2 : rw_cells psegsAUS md2 (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]).
    { eapply gz_call_cells;[exact Tc|exact Md2|exact FKd2|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Vd2 : rw_cells psegsAUS md2 (SPF + -104) sav).
    { eapply gz_call_cells;[exact Vc|exact Md2|exact FKd2|intros x X;left;eapply disjoint_outside;[exact SVW|rewrite <- VS;assumption]]. }
    assert (Bd2 : rw_cells psegsAUS md2 (q+24) [C1 (Z_to_bv 8 4)]).
    { eapply gz_call_cells;[exact Bc|exact Md2|exact FKd2|intros x X;apply FSH;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Erd2 : rw_cells psegsAUS md2 (f+192) [C4 (wz 0)]).
    { eapply gz_call_cells;[exact Erc|exact Md2|exact FKd2|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    destruct (gz_call_queries m md2 p mode past pos skip err msg0 id k HB NK TC EC Kd2) as (Eofg & Tellg & Errg).
    pose proof (gz_hblk md2 p id k HAd2 HB P8 NK PR) as GBg.
    eapply (ser_gz_error_returnSAU RNG _ p (f+192) mode err msg0 lo); rewrite ?unsigned_lit by lia;
      [exact MId2|exact STd2|lia|exact LA|exact Rstk|exact RI|right;repeat first [assumption|solve [left;lia]|split]|
       right;split;[lia|];split;[lia|];split;[exists (wz 0);exact Erd2|];split;[clear - F64;Z.div_mod_to_equations;lia|];
       split;[apply gz_err_shadow;[exact F64|exact Bd2]|]; split;[exact A192|];split;[exact R192|];
       split;[rewrite Q192,NS;exact R24|];split;[lia|left;lia]|
       intros mx a b c d' e g NO;rewrite STORES in NO;discriminate|].
    intros mg vg_0 vg_1 vg_2 vg_3 vg_4 vg_5 YESg Cg Mg Wg MIg STg GPg. rewrite ?unsigned_lit in Mg, STg by lia. rewrite ret_pc_even by (vm_compute;easy).
    assert (Hg : rw_cells psegsAUS mg f [C8 hdr]) by (eapply rw_cells_transport; [exact Hd2|exact Mg|exact Wg|gz_disjoint]).
    assert (Tg : rw_cells psegsAUS mg (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]) by (eapply rw_cells_transport; [exact Td2|exact Mg|exact Wg|gz_disjoint]).
    assert (Vg : rw_cells psegsAUS mg (SPF + -104) sav) by (eapply rw_cells_transport; [exact Vd2|exact Mg|exact Wg|gz_disjoint]).
    assert (Bg : rw_cells psegsAUS mg (q+24) [C1 (Z_to_bv 8 4)]) by (eapply rw_cells_transport; [exact Bd2|exact Mg|exact Wg|gz_disjoint]).
    assert (Kg : A_serKeptA.ser_keepA LB win m mg).
    { eapply A_serKeptA.ser_keep_stepA; [exact Kd2|exact Mg|]. intros x X KX. pose proof (OUT x X KX) as O.
      unfold small in O; cbn [outside] in O |- *. clear - O;repeat split;try exact I;lia. }
    pose proof (wmono_trans psegsAUS m md2 mg WMd2 Wg) as WMg.
    lazymatch type of SCd2 with A_serU32A.scellsA _ _ ?s =>
      assert (SCg : A_serU32A.scellsA mg S s) by (unfold A_serU32A.scellsA in SCd2 |- *;eapply rw_cells_transport;[exact SCd2|exact Mg|exact Wg|gz_disjoint]);
      assert (Pg : gz_scalar_preSAU AI L st BL RNG S QS sp lo W s mg) end.
    { eapply gz_rebuild;[exact Pd2|exact Mg|exact Wg|exact MIg|exact SCg|gz_client| | | | | | ]. all: gz_disjoint. }
    eapply (ser_gz_error_low_returnSAU AI HSM0 FREL FFLAG); [exact Pg|exact Cg|exact R192|].
    unfold gz_scalar_contSAU.
    intros mh u6_5 u6_6 u6_7 u6_10 u6_11 u6_12 u6_13 u6_14 u6_15 u6_16 u6_17 u6_28 u6_29 u6_30 u6_31 Mh Wh FKh MIh STh BASEh UAh UGh HAh SZh ZSh SCh GPh.
    rewrite ret_pc_even by (vm_compute;easy).
    lazymatch type of SCh with A_serU32A.scellsA _ _ ?stamped =>
      assert (Ph : gz_scalar_preSAU AI L st BL RNG S QS sp lo W stamped mh) end.
    { unfold gz_scalar_preSAU;repeat (split;[eassumption|]); eassumption. }
    assert (Kh : A_serKeptA.ser_keepA LB win m mh).
    { eapply gz_call_keeps; [exact Kg|exact Mh|exact FKh]. }
    pose proof (wmono_trans psegsAUS m mg mh WMg Wh) as WMh.
    assert (Hh : rw_cells psegsAUS mh f [C8 hdr]).
    { eapply gz_call_cells;[exact Hg|exact Mh|exact FKh|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Th : rw_cells psegsAUS mh (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]).
    { eapply gz_call_cells;[exact Tg|exact Mh|exact FKh|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Vh : rw_cells psegsAUS mh (SPF + -104) sav).
    { eapply gz_call_cells;[exact Vg|exact Mh|exact FKh|intros x X;left;eapply disjoint_outside;[exact SVW|rewrite <- VS;assumption]]. }
    assert (Bh : rw_cells psegsAUS mh (q+24) [C1 (Z_to_bv 8 4)]).
    { eapply gz_call_cells;[exact Bg|exact Mh|exact FKh|intros x X;apply FSH;cbn [cells_size csize Nat.add] in X;lia]. }
    eapply (ser_gz_error_high_returnSAU AI HSM0 FREL FFLAG); [exact Ph|].
    unfold gz_scalar_contSAU.
    intros mi u7_5 u7_6 u7_7 u7_10 u7_11 u7_12 u7_13 u7_14 u7_15 u7_16 u7_17 u7_28 u7_29 u7_30 u7_31 Mi Wi FKi MIi STi BASEi UAi UGi HAi SZi ZSi SCi GPi.
    rewrite ret_pc_even by (vm_compute;easy).
    lazymatch type of SCi with A_serU32A.scellsA _ _ ?stamped =>
      assert (Pi : gz_scalar_preSAU AI L st BL RNG S QS sp lo W stamped mi) end.
    { unfold gz_scalar_preSAU;repeat (split;[eassumption|]); eassumption. }
    assert (Ki : A_serKeptA.ser_keepA LB win m mi).
    { eapply gz_call_keeps; [exact Kh|exact Mi|exact FKi]. }
    pose proof (wmono_trans psegsAUS m mh mi WMh Wi) as WMi.
    assert (Hi : rw_cells psegsAUS mi f [C8 hdr]).
    { eapply gz_call_cells;[exact Hh|exact Mi|exact FKi|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Ti : rw_cells psegsAUS mi (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]).
    { eapply gz_call_cells;[exact Th|exact Mi|exact FKi|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Vi : rw_cells psegsAUS mi (SPF + -104) sav).
    { eapply gz_call_cells;[exact Vh|exact Mi|exact FKi|intros x X;left;eapply disjoint_outside;[exact SVW|rewrite <- VS;assumption]]. }
    assert (Bi : rw_cells psegsAUS mi (q+24) [C1 (Z_to_bv 8 4)]).
    { eapply gz_call_cells;[exact Bh|exact Mi|exact FKi|intros x X;apply FSH;cbn [cells_size csize Nat.add] in X;lia]. }
    destruct (gz_string_current m mi _ r str slack Pi WMIN HA Ki WMi INSTR RIMG BSTR SOK) as (pad & LP & DB & OK).
    eapply (ser_gz_string_returnSAU AI HSM0 FREL FFLAG _ RNG L st BL S QS r sp lo W _ str pad mi);
      try eassumption; [lia|intros _;rewrite LP;split;[exact RLO|];split;[exact RAPP|];split;[eapply A_serKeptA.ser_inblk_inclA;[exact INSTR|intros;right;assumption]|exact DB]|intros _;exact OK|].
    intros ms ra8 u8_5 u8_6 u8_7 u8_10 u8_11 u8_12 u8_13 u8_14 u8_15 u8_16 u8_17 u8_28 u8_29 u8_30 u8_31 Ms Ws FKs MIs STs BASEs UAs UGs HAs SZs ZSs SCs GPs HCs BCs ZCs.
    lazymatch type of SCs with A_serU32A.scellsA _ _ ?stamped =>
      assert (Ps : gz_scalar_preSAU AI L st BL RNG S QS sp lo W stamped ms) end.
    { unfold gz_scalar_preSAU;repeat (split;[eassumption|]); eassumption. }
    assert (Ks : A_serKeptA.ser_keepA LB win m ms).
    { eapply gz_call_keeps; [exact Ki|exact Ms|exact FKs]. }
    pose proof (wmono_trans psegsAUS m mi ms WMi Ws) as WMs.
    assert (Hs : rw_cells psegsAUS ms f [C8 hdr]).
    { eapply gz_call_cells;[exact Hi|exact Ms|exact FKs|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Ts : rw_cells psegsAUS ms (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]).
    { eapply gz_call_cells;[exact Ti|exact Ms|exact FKs|intros x X;apply FD;cbn [cells_size csize Nat.add] in X;lia]. }
    assert (Vs : rw_cells psegsAUS ms (SPF + -104) sav).
    { eapply gz_call_cells;[exact Vi|exact Ms|exact FKs|intros x X;left;eapply disjoint_outside;[exact SVW|rewrite <- VS;assumption]]. }
    assert (Bs : rw_cells psegsAUS ms (q+24) [C1 (Z_to_bv 8 4)]).
    { eapply gz_call_cells;[exact Bi|exact Ms|exact FKs|intros x X;apply FSH;cbn [cells_size csize Nat.add] in X;lia]. }
    eapply evtF_cut;[eapply ser_gz_releaseSAU;[exact MIs|lia|lia|exact Bs|exact R24]|].
    intros last (mf & -> & Mf & Wf & MIf & RED).
    assert (Hf : rw_cells psegsAUS mf f [C8 hdr]) by (eapply rw_cells_transport; [exact Hs|exact Mf|exact Wf|gz_disjoint]).
    assert (Tf : rw_cells psegsAUS mf (f+504) [C8 (wz (AFake_iface.fflag L 3 f))]) by (eapply rw_cells_transport; [exact Ts|exact Mf|exact Wf|gz_disjoint]).
    assert (Vf : rw_cells psegsAUS mf (SPF + -104) sav) by (eapply rw_cells_transport; [exact Vs|exact Mf|exact Wf|gz_disjoint]).
    assert (Kf : A_serKeptA.ser_keepA LB win m mf).
    { eapply A_serKeptA.ser_keep_stepA; [exact Ks|exact Mf|]. intros x X KX. pose proof (OUT x X KX) as O.
      unfold small in O; cbn [outside] in O |- *. clear - O;repeat split;try exact I;lia. }
    pose proof (wmono_trans psegsAUS m ms mf WMs Wf) as WMf.
    lazymatch type of SCs with A_serU32A.scellsA _ _ ?s =>
      assert (SCf : A_serU32A.scellsA mf S s) by (unfold A_serU32A.scellsA in SCs |- *;eapply rw_cells_transport;[exact SCs|exact Mf|exact Wf|gz_disjoint]);
      assert (Pf : gz_scalar_preSAU AI L st BL RNG S QS sp lo W s mf) end.
    { eapply gz_rebuild;[exact Ps|exact Mf|exact Wf|exact MIf|exact SCf|gz_client| | | | | | ]. all: gz_disjoint. }
    pose proof Pf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAf & _).
    pose proof (FFLAG _ _ _ _ _ 3 f _ HAf (or_introl eq_refl)) as (FLC & _).
    assert (MAPf : MemRel.mapped mf q 64).
    { intros x X. specialize (MAP x X). pose proof (WMf x) as WM. rewrite !ref_wview_overlay in WM by lia. exact (WM MAP). }
    apply evtF_done. unfold gz_kind_tailSAU. do 23 eexists. split;[reflexivity|].
    split;[exact Pf|]. split;[exact Kf|]. split;[exact WMf|]. split;[exact Hf|]. split;[exact Tf|]. split;[exact FLC|]. split;[exact Vf|exact MAPf].
  Qed.
End Kind.

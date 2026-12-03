(*                      (              ):       decimal IMAGE values written by name (                 , the rule of          's Zc twins): AddrA.img_hi x7; (addr! (AddrA.img_hi / 8)) x2; (addr! (AFake_iface.FAKESZ / 8)) x3. No other change to the relabel_a1 + repath_a1 text. *)
(* reloc14 cdd158170a0c53fc1f19e0665731f4c4 *)
(*         (ENT = A_infwJRe.infw_entry2A, part K): the hbuf frame's flag pointer. fkpA from FrameFlagA.fake_flag_a's
   facts at m' (the flag byte in the flag area, ablk, in the footprint, apart from F's own frame); and ENT's KEEP clause:
   across any M2 that agrees with m' outside the body's frame (InflA_CallF.bodyXA, with put1 <= out_cap: fit Q4), the
   cell F + 56 = flagp (ENT's rw_cells at F; bodyXA's SCR leaves [F + 56, F + 64) out by design), F's shadow and the
   flag byte mapped (mapping only grows), and the crc tables' shadow (bodyXA misses it; the fake region in client
   memory: fit Q5). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (*            addr! *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwStmt A_infwEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZIBA Require IbE3aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_CallB InflA_CallF.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* shadow arithmetic: unfold the shadow map and close by lia over the division equations *)
Ltac sharK :=
  unfold shadow_of, SHB, nshz in *; rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
  rewrite ?Z2Nat.id in * by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.

(** the callees' 16 KiB stack's shadow misses the hbuf frame's flag-pointer word *)
Lemma sh_cs_FK : forall (FA F x : Z), 17594333495296 + 16384 <= FA -> FA <= 2 ^ 47 ->
  ((AddrA.img_hi <= F /\ F + 64 <= 2147446784) \/ 17594333495296 <= F) ->
  shadow_of (FA - 16384) <= x < shadow_of (FA - 16384) + Z.of_nat (nshz (FA - 16384) 16384) ->
  F + 56 <= x < F + 64 -> False.
Proof.
  intros FA F x H1 H2 HF H Hx. unfold shadow_of, SHB, nshz in H. rewrite !Z.shiftr_div_pow2 in H by lia.
  change (2 ^ 3) with 8 in H. rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

(** the shadow map's bounds the separations use (each with its own context, so lia sees only them) *)
Lemma sh_geK : forall a, 0 <= a -> 2147450880 <= shadow_of a.
Proof. intros a Ha. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma sh_lowerK : forall a, AddrA.img_hi <= a -> 2147450880 + (addr! (AddrA.img_hi / 8)) <= shadow_of a.
Proof. intros a Ha. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma sh_upK : forall a, 0 <= a -> a + 64 <= 2 ^ 47 -> shadow_of a + 8 <= 17594333495296.
Proof. intros a H0 H1. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma sh_fakeK : forall a, 0 <= a -> a + 11571200 <= 2 ^ 47 -> shadow_of a + (addr! (AFake_iface.FAKESZ / 8)) <= 17594333495296.
Proof. intros a H0 H1. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma tab_shK : forall P len x, 0 <= P -> P + len <= AddrA.img_hi -> 0 < len ->
  shadow_of P <= x < shadow_of P + Z.of_nat (nshz P len) -> 2147450880 <= x < 2147450880 + (addr! (AddrA.img_hi / 8)).
Proof.
  intros P len x H0 H1 H2 H. unfold shadow_of, SHB, nshz in H. rewrite !Z.shiftr_div_pow2 in H by lia.
  change (2 ^ 3) with 8 in H. rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

Section KeepA.
  Context {rc : runConstT}.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

  (** fkpA from the flag's facts *)
  Lemma ent_fkpA : forall (R0 : bvmap 5 word) (L : ABase.alayout) (RNG : footprint)
      (SP lo pv S inp n outp ocap W WN flush TOT0 F flagp : Z),
    ATOP + 4096 <= lo -> lo + A_infwStmt.INFW_STACK_A <= SP ->
    ABase.ablk flagp (flagp + 1) -> flagp + 1 <= ATOP -> (flagp + 1 <= F \/ F + 64 <= flagp) -> rng RNG flagp 1 ->
    InflA_CallB.fkpA (A_infwEntry.infw_cvA R0 SP pv S inp outp W n ocap WN flush TOT0 F L) RNG flagp.
  Proof.
    intros R0 L RNG SP lo pv S inp n outp ocap W WN flush TOT0 F flagp AL LS ABK FT FD RF.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    unfold A_infwStmt.INFW_STACK_A in LS.
    unfold InflA_CallB.fkpA, A_infwEntry.infw_cvA. cbn [ca_sp ca_NF].
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in ABK.
    split; [lia|]. split; [lia|]. split; [exact FD|]. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia| exact RF].
  Qed.

  (** the KEEP clause *)
  Lemma ent_keepA : forall (R0 : bvmap 5 word) (L : ABase.alayout) (m' : mem)
      (SP lo pv S inp n outp ocap W WN flush TOT0 F flagp : Z) (j0 j1 j2 : word) (jk : list byte),
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + A_infwStmt.INFW_STACK_A <= SP -> SP <= 2 ^ 47 ->
    ABase.ablk F (F + 64) -> F mod 64 = 0 ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    ABase.al_fake L <= F -> F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ ->
    amem_rng pv 112 -> (pv + 112 <= F \/ F + 64 <= pv) ->
    amem_rng S 7176 -> (S + 7176 <= F \/ F + 64 <= S) ->
    0 <= ocap -> (0 < ocap -> amem_rng outp ocap /\ (outp + ocap <= F \/ F + 64 <= outp)) ->
    rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz flagp)] -> shw psegs m' F 64 ->
    (forall x : word, bv_unsigned x = flagp -> m' x <> None) ->
    Ck6aStmt.ck_tabs_shz0 m' ->
    forall (M2 : mem) (put0 put1 : Z), 0 <= put0 -> put1 <= ocap ->
      (forall x : word,
         ~ InflA_CallF.bodyXA (A_infwEntry.infw_cvA R0 SP pv S inp outp W n ocap WN flush TOT0 F L) put0 put1
             (bv_unsigned x) -> M2 x = m' x) ->
      (forall x, m' x <> None -> M2 x <> None) ->
      InflA_CallB.fkfA (A_infwEntry.infw_cvA R0 SP pv S inp outp W n ocap WN flush TOT0 F L) M2 flagp
      /\ Ck6aStmt.ck_tabs_shz0 M2.
  Proof.
    intros R0 L m' SP lo pv S inp n outp ocap W WN flush TOT0 F flagp j0 j1 j2 jk AL HL LS SP47 ABK F64 FKA FF FT
      PVA PVF SAM SF OC0 OPOS FRC SWF FLM CKT M2 put0 put1 P0 P1 HK GR.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (fa_ofA_bounds SP) as (Fa1 & Fa2). unfold IA_SAVE in Fa1.
    unfold A_infwStmt.INFW_STACK_A in LS.
    set (FA := fa_ofA SP) in *.
    set (FK := ABase.al_fake L) in *.
    unfold AFake_iface.FAKESZ in *.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in ABK, FKA.
    unfold amem_rng, HIGHMEM_LO in PVA, SAM, HL.
    (* the output's range in bodyXA, as a plain interval inside the output (or empty) *)
    assert (OUT : put1 <= put0 \/ (0 < ocap /\ (outp + ocap <= F \/ F + 64 <= outp)
                                   /\ ((0 <= outp /\ outp + ocap <= SHB) \/ (17594333495296 <= outp /\ outp + ocap <= 2 ^ 47)))).
    { destruct (Z_le_gt_dec put1 put0) as [E|E]; [left; exact E| right].
      assert (OP : 0 < ocap) by lia. destruct (OPOS OP) as (A1 & A2). unfold amem_rng, HIGHMEM_LO in A1.
      split; [exact OP|]. split; [exact A2| exact A1]. }
    clear OPOS.
    (* M2 agrees with m' outside bodyXA's ranges, as one range list *)
    set (BX := [(FA, SP - FA); (F, 24); (F + 32, 4); (shadow_of F, 8); (FA - IA_CSTK, IA_CSTK);
                (shadow_of (FA - IA_CSTK), Z.of_nat (nshz (FA - IA_CSTK) IA_CSTK)); (S, 7176); (pv, 112);
                (outp + put0, put1 - put0)] ++ A_infwEntry.fk_scrA L F).
    assert (AG2 : agree_out BX m' M2).
    { intros x Hx. apply HK. intros HB. apply Hx. unfold InflA_CallF.bodyXA, A_infwEntry.infw_cvA in HB.
      cbn [ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB ca_NI ca_NO ca_WN ca_NF ca_CSP ca_SCR] in HB. fold FA in HB.
      unfold BX. cbn [in_franges app].
      destruct HB as [H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]].
      - left. lia.
      - right; left. lia.
      - right; right; left. lia.
      - right; right; right; left. lia.
      - do 4 right. left. lia.
      - do 5 right. left. lia.
      - do 6 right. left. lia.
      - do 7 right. left. lia.
      - do 8 right. left. lia.
      - do 9 right. exact H. }
    (* the flag-pointer cell at m', and F's shadow mapped *)
    pose proof (IbE3aA.rw_cells_cell8A m' F _ 56%nat flagp FRC eq_refl) as C56. cbn [Z.of_nat] in C56.
    assert (SHM : forall x : word, shadow_of F <= bv_unsigned x < shadow_of F + 8 -> m' x <> None).
    { intros x Hx. apply (IbE3aA.mapped_of_wr_atA m' (shadow_of F) 8).
      - unfold shw in SWF. replace (Z.of_nat (nshz F 64)) with 8 in SWF; [exact SWF|].
        unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((F + 64 - 1) / 8 - F / 8 + 1) with 8 by (clear - F64; Z.div_mod_to_equations; lia). reflexivity.
      - right. clear - ABK. sharK.
      - lia. }
    (* the disjointness of the cell [F + 56, F + 64) from bodyXA's ranges *)
    assert (DC : disj_franges BX (F + 56) 8).
    { intros x Hx Hin. unfold BX in Hin. cbn [in_franges app] in Hin.
      unfold A_infwEntry.fk_scrA, AFake_iface.FAKESZ in Hin. cbn [in_franges] in Hin. fold FK in Hin.
      unfold IA_CSTK in *.
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [clear - ABK Hx H; sharK|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [exact (sh_cs_FK FA F x ltac:(lia) ltac:(lia) ltac:(lia) H ltac:(lia))|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [lia|].
      destruct Hin as [H|Hin]; [| destruct Hin].
      pose proof (sh_geK FK ltac:(lia)) as G1. pose proof (sh_fakeK FK ltac:(lia) ltac:(lia)) as G2.
      clear - ABK FKA FF FT Hx H G1 G2. clearbody FK. change (11571200 / 8) with (addr! (AFake_iface.FAKESZ / 8)) in *.
      set (sK := shadow_of FK) in *. clearbody sK. lia. }
    (* the crc tables lie in the image; their shadow misses bodyXA's ranges *)
    assert (DT : forall P len, 0 <= P -> P + len <= AddrA.img_hi -> 0 < len -> disj_franges BX (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H0 H1 H2 x Hx Hin. unfold BX in Hin. cbn [in_franges app] in Hin.
      unfold A_infwEntry.fk_scrA, AFake_iface.FAKESZ in Hin. cbn [in_franges] in Hin. fold FK in Hin.
      unfold IA_CSTK in *.
      pose proof (tab_shK P len x H0 H1 H2 Hx) as TB.
      pose proof (sh_lowerK F ltac:(lia)) as LF. pose proof (sh_lowerK (FA - 16384) ltac:(lia)) as LC.
      pose proof (sh_lowerK FK ltac:(lia)) as LK.
      clear - Hin TB LF LC LK ABK FKA FF FT Fa1 LS HL PVA SAM OUT P0 P1.
      clearbody FA FK. unfold SHB in *. change (11571200 / 8) with (addr! (AFake_iface.FAKESZ / 8)) in *.
      set (s1 := shadow_of F) in *. set (s2 := shadow_of (FA - 16384)) in *. set (s3 := shadow_of FK) in *.
      set (n2 := Z.of_nat (nshz (FA - 16384) 16384)) in *. clearbody s1 s2 s3 n2.
      repeat (destruct Hin as [H|Hin]; [lia|]).
      destruct Hin. }
    pose proof CKT as (T1 & T2 & T3).
    assert (BT1 : 0 <= AddrA.d_crc_table /\ AddrA.d_crc_table + 1024 <= AddrA.img_hi) by (split; vm_compute; congruence).
    assert (BT2 : 0 <= AddrA.d_crc_braid_table /\ AddrA.d_crc_braid_table + 4096 <= AddrA.img_hi) by (split; vm_compute; congruence).
    assert (BT3 : 0 <= AddrA.d_x2n_table /\ AddrA.d_x2n_table + 128 <= AddrA.img_hi) by (split; vm_compute; congruence).
    split.
    - unfold InflA_CallB.fkfA, A_infwEntry.infw_cvA. cbn [ca_NF].
      split; [intros x Hx; apply GR; exact (SHM x Hx)|].
      split; [| intros x Hx; apply GR; exact (FLM x Hx)].
      apply (cell_agree_out s6a_segs BX m' M2 (F + 56) 8 flagp AG2 DC); [lia | lia | exact C56].
    - split; [| split].
      + exact (ShadowE1.shz0_agree s6a_segs BX m' M2 _ _ AG2
                 (DT AddrA.d_crc_table 1024 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
      + exact (ShadowE1.shz0_agree s6a_segs BX m' M2 _ _ AG2
                 (DT AddrA.d_crc_braid_table 4096 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
      + exact (ShadowE1.shz0_agree s6a_segs BX m' M2 _ _ AG2
                 (DT AddrA.d_x2n_table 128 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
  Qed.
End KeepA.

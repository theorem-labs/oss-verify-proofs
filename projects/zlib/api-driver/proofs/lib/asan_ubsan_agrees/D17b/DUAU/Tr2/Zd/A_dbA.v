(*                      (                                         , under             's                  ;                      ):
   AU                        =               r14 (                         ,                   ) of the placed walk-free DUA r2
   D17b/DUA/Tr2/Zd/A_dbA.v (                  , md5         ; five-pattern guard OK): 16 path rewrites, 5 REVIEW-VOCAB lines
   (ArmStmtA.ab3_addr / ab3_size only: the AU ArmStmtA's same projections), namecheck 0 names, decscan 0. Theorem deflateBound_okA
   : A_dbStmt.deflateBound_stmtA = the placed AU statement, word for word. The walk is my AU          (the 11-15 Both route), so the
   proof takes the Both A_dbA's FOUR PROOF LINES (      D17b/Both/DUA/Zd/A_dbA.v, its header l.2-11): IWR kept from dsk_invA and
   `ltac:(clear - IWR; lia)` for the walk's strict `-2 ^ 31 < wrap` (UBSan's |wrap| check); y29 bound and the witness of t4' (the
   walk clobbers x29).                          Uses          's AU Zd/ZdLiftKitA          / ZdLiftKit2A          (published,
   not placed in           copies, PROVISIONAL). Symbol plus offset only. *)
(*         (contract 11,           item 2;           ): A_dbStmt.deflateBound_stmtA (r1) PROVED for srep_defA. The
   walk is A_dbF.adb_walkA, run on the twin ds' at its witnesses. The user header comes from trepA (head_repA: the
   struct, its extra, name and comment buffers), its shadow and footprint from the arena's slice facts, its place
   from r1's premise; the result is the model's deflateBound_gm by ZdModelU.deflateBound_gm_eq and the twin's DREL. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a DS6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_hsiteS A_u32.   (* A_lrdefA: GONE on r2 (                 ); its helpers are local below *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.   (* the local helpers' proofs *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_drkStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA ZdStmtA A_dbStmt A_dbF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdModelU.
(* H_sergzw: EXCLUDED in       (the      serializer kit); cstr_split is local below *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).   (* the local helpers *)
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation to_bytesL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes.

(** the model's strlen is cstr_of's length *)
(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.222 *)
Lemma in_firstn_inL {A} : forall (l : list A) n x, In x (firstn n l) -> In x l.
Proof. intros l n x H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H. Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.250 *)
Lemma hd_inL : forall (l : list (Z * gz_header)) id, In id (map fst l) -> In (id, DslZlib.hd_lookup l id) l.
Proof.
  induction l as [|[i h] l IH]; intros id Hin; [destruct Hin|].
  cbn in Hin |- *. destruct (Z.eqb_spec i id) as [<-|NE]; [left; reflexivity|].
  right. apply IH. destruct Hin as [E|Hin]; [congruence| exact Hin].
Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.257 *)
Lemma nshz80L : forall P, 0 <= P -> P mod 8 = 0 -> Z.of_nat (nshz P 80) = 10.
Proof.
  intros P P0 P8. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.263 *)
Lemma wsr_shzL : forall RNG P n, 0 <= P -> 0 < n -> CalleeF6a.win_shad_rng RNG P n ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG P n HP Hn H.
  assert (D : rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1)).
  { unfold CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in H.
    rewrite ?Z.shiftr_div_pow2 in H by lia. change (2 ^ 3) with 8 in *.
    eapply ExecF.rng_sub; [exact H | |]; Z.div_mod_to_equations; lia. }
  unfold shadow_of, nshz, SHB. rewrite ?Z.shiftr_div_pow2 by lia.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). exact D.
Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.276 *)
Lemma shz_al_shz0L : forall (m : mem) P len, 0 <= P -> 0 < len -> (P + len) mod 8 = 0 -> shz psegs m P len ->
  shz0 psegs m P len.
Proof.
  intros m P len H0 H1 H8 (r & LAST & U). unfold shz0.
  destruct LAST as [-> | (R1 & R2)]; [| exfalso; Z.div_mod_to_equations; lia].
  unfold shz_bytes in U. pose proof (nshz_pos P len H0 H1) as NP.
  replace (nshz P len) with (Nat.pred (nshz P len) + 1)%nat by lia.
  rewrite repeat_app. exact U.
Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.286 *)
Lemma rw_cells_consL : forall (m : mem) A A' c cs, rw_cells psegs m A [c] -> rw_cells psegs m A' cs ->
  A' = A + Z.of_nat (csize c) -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A A' c cs H1 H2 E. change (c :: cs) with ([c] ++ cs). apply Startup_kit.rw_cells_app. split; [exact H1|].
  cbn [cells_size Nat.add]. rewrite Nat.add_0_r. rewrite <- E. exact H2.
Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.293 *)
Lemma wr_at_subL : forall (m : mem) A n A' n', Mem.wr_at psegs m A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  Mem.wr_at psegs m A' n'.
Proof.
  intros m A n A' n' (W0 & W1 & W) L1 L2 L3. split; [lia|]. split; [lia|]. intros i Hi.
  replace (A' + i) with (A + (A' - A + i)) by lia. apply W. lia.
Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.299 *)
Lemma cell_rw_C8L : forall (m : mem) a v A n, MemRel.cell psegs m a 8 v -> Mem.wr_at psegs m A n -> A <= a ->
  a + 8 <= A + n -> rw_cells psegs m a [C8 (wz v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subL; [exact W| lia| lia| lia].
Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.305 *)
Lemma cell_rw_C4L : forall (m : mem) a v A n, MemRel.cell psegs m a 4 v -> Mem.wr_at psegs m A n -> A <= a ->
  a + 4 <= A + n -> rw_cells psegs m a [C4 (wz v)].
Proof.
  intros m a v A n C W L1 L2. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs); [exact C| lia| lia]|]. cbn. eapply wr_at_subL; [exact W| lia| lia| lia].
Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.354 *)
Lemma ds6a_gzheadL : forall (m : mem) S p ds, DS6a.ds6a_scalars m S p ds ->
  MemRel.cell Segs6a.s6a_segs m (S + 56) 8 (ds_gzhead ds).
Proof. intros m S p ds H. exact (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 7 56 8%nat _ H eq_refl eq_refl). Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.360 *)
Lemma ds6a_hash_bitsL : forall (m : mem) S p ds, DS6a.ds6a_scalars m S p ds ->
  MemRel.cell Segs6a.s6a_segs m (S + 136) 4 (ds_hash_bits ds).
Proof. intros m S p ds H. exact (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 20 136 4%nat _ H eq_refl eq_refl). Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.416 *)
Lemma bytes_at_prefixL : forall (m : mem) a bs n, Mem.bytes_at psegs m a bs -> Mem.bytes_at psegs m a (firstn n bs).
Proof.
  intros m a bs n (B0 & B1 & B). split; [lia|]. split; [rewrite length_firstn; lia|].
  intros i Hi. rewrite length_firstn in Hi. rewrite nth_error_firstn, (proj2 (Nat.ltb_lt i n)) by lia. apply B. lia.
Qed.

(* local copy (   ,                  ): 11-15 D17b/DU/Sp/H_sergzw.v l.50 *)
Lemma cstr_split : forall l, In 0 l -> exists rest, l = DslZlib.cstr_of l ++ 0 :: rest /\ ~ In 0 (DslZlib.cstr_of l).
Proof.
  induction l as [|c r IH]; intros H; [destruct H|]. cbn [DslZlib.cstr_of].
  destruct (Z.eqb_spec c 0) as [->|NE].
  - exists r. split; [reflexivity| intros []].
  - destruct H as [E|H]; [exfalso; exact (NE E)|]. destruct (IH H) as (rest & E & N). exists rest.
    split; [cbn [app]; f_equal; exact E|]. intros [E'|X]; [apply NE; exact E'| exact (N X)].
Qed.

Lemma zstrlen_cstrA : forall l, DeflateApi2.zstrlen l = length (DslZlib.cstr_of l).
Proof.
  induction l as [|c l IH]; [reflexivity|]. cbn [DeflateApi2.zstrlen DslZlib.cstr_of].
  destruct (c =? 0); cbn [length]; [reflexivity| rewrite IH; reflexivity].
Qed.

(** wrap32 is the low 32 bits *)
Lemma wrap32_modA : forall x, wrap32 x = x mod 2 ^ 32.
Proof. intros x. unfold wrap32. change 4294967295 with (Z.ones 32). apply Z.land_ones. lia. Qed.

(** a shadow byte of a range whose window's shadow is in the footprint *)
Lemma sh_rng1A : forall RNG P n j, 0 <= P -> 0 < n -> CalleeF6a.win_shad_rng RNG P n -> 0 <= j < n ->
  rng RNG (Z.shiftr (P + j) 3 + 2147450880) 1.
Proof.
  intros RNG P n j P0 N0 W J. pose proof (wsr_shzL RNG P n P0 N0 W) as R.
  unfold shadow_of, nshz, SHB in R.
  rewrite Z2Nat.id in R by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  eapply ExecF.rng_sub; [exact R| |]; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
    Z.div_mod_to_equations; lia.
Qed.

(** a payload of the arena: its block is one of LA's *)
Lemma pay_inA : forall (LA : list ablk3) blk, In blk (A_hsiteS.pay_arenaA LA) -> In blk LA.
Proof. intros LA blk H. unfold A_hsiteS.pay_arenaA in H. exact (in_firstn_inL _ _ _ H). Qed.

(** a NUL-terminated header buffer of the table: deflateBound's string facts and the model's share *)
Lemma db_strA : forall RNG (m : mem) LA HA key o p lo sp,
  ZtRepA.obuf_ptrA HA key o p -> ZtRepA.obuf_cellsA m LA HA key o -> (forall l, o = Some l -> In 0 l) ->
  (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  (forall blk, In blk LA -> snd (fst blk) + snd blk <= lo \/ sp <= snd (fst blk)) -> lo + 16 <= sp ->
  exists bs, A_dbF.adbA_str RNG m sp p bs /\ gz_strlen1 o = ZdRawU.gz_strl p bs
             /\ Z.of_nat (length bs) < 2 ^ 16 /\ 0 <= p < 2 ^ 64.
Proof.
  intros RNG m LA HA key [l|] p lo sp PT OC NUL LAS LAA LS; cbn [ZtRepA.obuf_ptrA ZtRepA.obuf_cellsA] in *.
  2: { subst p. exists []. split; [intros X; exfalso; exact (X eq_refl)|]. split; [reflexivity| cbn; lia]. }
  destruct OC as (p' & Hp' & IA & RW & P0 & PT2 & PL & BY). rewrite PT in Hp'. injection Hp' as <-.
  destruct (cstr_split l (NUL l eq_refl)) as (rest & El & NZ).
  assert (ZL : Z.of_nat (DeflateApi2.zstrlen l) = Z.of_nat (length (DslZlib.cstr_of l)))
    by (rewrite zstrlen_cstrA; reflexivity).
  set (c := DslZlib.cstr_of l) in *. clearbody c.
  assert (Fc : Forall (fun v => 0 <= v < 256) c) by (rewrite El in BY; apply Forall_app in BY; tauto).
  assert (LL : Z.of_nat (length l) = Z.of_nat (length c) + 1 + Z.of_nat (length rest))
    by (rewrite El at 1; rewrite length_app; cbn [length]; lia).
  assert (LC : length (to_bytesL c) = length c)
    by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes; apply length_map).
  exists (to_bytesL c). rewrite LC.
  destruct IA as (blk & IB & EP & EN).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size in EP, EN.
  pose proof (pay_inA LA blk IB) as IBL.
  destruct (LAS blk IBL p (Z.of_nat (length c) + 1) ltac:(lia) ltac:(lia) ltac:(lia)) as (SZ & AW & RS & WS).
  pose proof (LAA blk IBL) as AP.
  pose proof AW as (AM & _).
  unfold amem_rng, SHB, HIGHMEM_LO in AM.
  split.
  { intros _. rewrite LC. split.
    - (* the bytes: the buffer's first len + 1 *)
      assert (BL : Mem.bytes_at psegs m p (map (fun v => Z_to_bv 8 v) l)).
      { destruct RW as ((_ & B) & _). cbn [cells_bytes cbytes ZtRepA.zbytesA] in B. rewrite app_nil_r in B. exact B. }
      assert (E : to_bytesL c ++ [Z_to_bv 8 0] = firstn (length c + 1) (map (fun v => Z_to_bv 8 v) l)).
      { rewrite El at 1. rewrite map_app. cbn [map].
        replace (length c + 1)%nat with (length (map (fun v => Z_to_bv 8 v) c) + 1)%nat by (rewrite length_map; lia).
        rewrite firstn_app_2. cbn [firstn]. reflexivity. }
      unfold u8ro. rewrite E. apply bytes_at_prefixL. exact BL.
    - split.
      { rewrite Forall_forall. intros b Hb.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes in Hb. apply in_map_iff in Hb as (x & <- & Hx).
        rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
        rewrite Forall_forall in Fc. rewrite Z.mod_small by exact (Fc x Hx).
        intros E0. apply NZ. rewrite <- E0. exact Hx. }
      split; [lia|]. split; [lia|]. split; [lia|].
      split; [exact SZ|]. split; [exact RS|].
      intros j Hj. exact (sh_rng1A RNG p (Z.of_nat (length c) + 1) j ltac:(lia) ltac:(lia) WS ltac:(lia)). }
  split; [| lia].
  cbn [gz_strlen1]. unfold ZdRawU.gz_strl. rewrite (proj2 (Z.eqb_neq p 0)) by lia. rewrite LC. lia.
Qed.

Section DbA.
Context {rc : runConstT}.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.710 *)
Lemma cell_rw_C8S : forall (m : mem) S o v, MemRel.cell psegs m (S + o) 8 v -> Mem.wr_at psegs m S 5968 ->
  ((0 <=? o) && (o + 8 <=? 5968))%bool = true -> rw_cells psegs m (S + o) [C8 (wz v)].
Proof.
  intros m S o v C W B. apply andb_true_iff in B as (B1 & B2). apply Z.leb_le in B1, B2.
  eapply cell_rw_C8L; [exact C| exact W| lia| lia].
Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.716 *)
Lemma cell_rw_C4S : forall (m : mem) S o v, MemRel.cell psegs m (S + o) 4 v -> Mem.wr_at psegs m S 5968 ->
  ((0 <=? o) && (o + 4 <=? 5968))%bool = true -> rw_cells psegs m (S + o) [C4 (wz v)].
Proof.
  intros m S o v C W B. apply andb_true_iff in B as (B1 & B2). apply Z.leb_le in B1, B2.
  eapply cell_rw_C4L; [exact C| exact W| lia| lia].
Qed.

(* local copy (   ,                  ): 11-15 D17b/DUA/Sp/v l.736 *)
Lemma drk_status_ofL : forall ds, Deflate.deflateStateCheck ds = false -> A_drkStmt.drk_status_ok (ds_status ds).
Proof.
  intros ds CK. unfold Deflate.deflateStateCheck in CK. cbv zeta in CK. apply negb_false_iff in CK.
  unfold A_drkStmt.drk_status_ok. cbn [In].
  repeat (apply orb_true_iff in CK; destruct CK as [CK|CK]);
    apply Z.eqb_eq in CK; rewrite CK;
    unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE; lia.
Qed.


(** the user header a nonzero header id names: deflateBound's header facts and the model's four shares *)
Lemma db_hdrA : forall RNG (m : mem) t LA HA id gh lo sp,
  ZtRepA.trepA m t LA HA -> In id (map fst (DslZlib.zt_heads t)) -> HA id = Some gh ->
  (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) id) = Some l -> In 0 l) ->
  (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) id) = Some l -> In 0 l) ->
  (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  (forall blk, In blk LA -> snd (fst blk) + snd blk <= lo \/ sp <= snd (fst blk)) -> lo + 16 <= sp ->
  exists ex xl nm cm hc nbs cbs, A_dbF.adbA_hdr RNG m sp gh ex xl nm nbs cm cbs hc
    /\ (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) id) with
        | Some _ => wrap32 (2 + wrap32 (gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) id))) | None => 0 end)
       = (if ex =? 0 then 0 else (xl + 2) mod 2 ^ 32)
    /\ gz_strlen1 (gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) id)) = ZdRawU.gz_strl nm nbs
    /\ gz_strlen1 (gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) id)) = ZdRawU.gz_strl cm cbs
    /\ (if negb (gzh_hcrc (DslZlib.hd_lookup (DslZlib.zt_heads t) id) =? 0) then 2 else 0) = (if hc =? 0 then 0 else 2).
Proof.
  intros RNG m t LA HA id gh lo sp TR HI HAg NN NC LAS LAA LS.
  pose proof TR as (_ & _ & HR & _).
  assert (HE : ZtRepA.head_repA m LA HA (id, DslZlib.hd_lookup (DslZlib.zt_heads t) id))
    by exact (proj1 (Forall_forall _ _) HR _ (hd_inL _ _ HI)).
  set (g := DslZlib.hd_lookup (DslZlib.zt_heads t) id) in *.
  destruct HE as (_ & (s & Hs & IA & GC) & OE & ON & OC). rewrite HAg in Hs. injection Hs as <-.
  destruct GC as (A0 & A8 & AB & ex & nm & cm & PE & PN & PC & CTX & CTI & CXF & COS & CEX & CXL & CXM & CNM & CNX & CCM
                  & CCX & CHC & CDN & RTI & RXL & RXM & RNX & RCX & RTX & RXF & ROS & RHC & RDN).
  destruct (db_strA RNG m LA HA _ _ nm lo sp PN ON NN LAS LAA LS) as (nbs & SN & EN & LN & NR).
  destruct (db_strA RNG m LA HA _ _ cm lo sp PC OC NC LAS LAA LS) as (cbs & SC & EC & LC & CR).
  (* the struct's block *)
  destruct IA as (blk & IB & EP & EZ).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size in EP, EZ.
  change (Z.of_N SIZEOF_gz_header) with 80 in EZ.
  pose proof (pay_inA LA blk IB) as IBL.
  destruct (LAS blk IBL gh 80 ltac:(lia) ltac:(lia) ltac:(lia)) as (SZ & AW & RS & WS).
  pose proof (LAA blk IBL) as AP.
  pose proof AW as (AM & _). unfold amem_rng, SHB, HIGHMEM_LO in AM.
  (* extra *)
  assert (EXR : 0 <= ex < 2 ^ 64 /\ (match gzh_extra g with Some _ => ex <> 0 | None => ex = 0 end)).
  { revert PE OE. destruct (gzh_extra g) as [l|]; cbn [ZtRepA.obuf_ptrA ZtRepA.obuf_cellsA]; intros PE OE.
    - destruct OE as (p' & Hp' & _ & _ & P0 & PT2 & _). rewrite PE in Hp'. injection Hp' as <-. lia.
    - subst ex. lia. }
  exists ex, (gzh_extra_len g), nm, cm, (gzh_hcrc g), nbs, cbs.
  split.
  { unfold A_dbF.adbA_hdr.
    split; [exact A0|]. split; [exact A8|]. split; [lia|]. split; [lia|].
    split; [exact (proj1 CEX)|]. split; [lia|].
    split; [exact (proj1 CXL)|]. split; [lia|].
    split; [exact (proj1 CNM)|]. split; [lia|].
    split; [exact (proj1 CCM)|]. split; [lia|].
    split; [exact (proj1 CHC)|]. split; [lia|].
    split; [apply shz_al_shz0L; [lia| lia| clear - A8; Z.div_mod_to_equations; lia| exact SZ]|].
    split; [exact RS|].
    split; [pose proof (wsr_shzL RNG gh 80 ltac:(lia) ltac:(lia) WS) as K;
            rewrite (nshz80L gh) in K by lia; exact K|].
    split; [exact SN|]. split; [exact SC| lia]. }
  split.
  { destruct EXR as (EXR & EXS). revert EXS. destruct (gzh_extra g); intros EXS.
    - rewrite (proj2 (Z.eqb_neq ex 0) EXS), !wrap32_modA. rewrite (Z.mod_small (gzh_extra_len g)) by lia.
      f_equal. lia.
    - subst ex. reflexivity. }
  split; [exact EN|]. split; [exact EC|].
  destruct (gzh_hcrc g =? 0); reflexivity.
Qed.

(** ** the statement for srep_defA *)
Theorem deflateBound_okA : A_dbStmt.deflateBound_stmtA.
Proof.
  unfold A_dbStmt.deflateBound_stmtA.
  intros RNG L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv slen z ds SR TR HN (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM) SAP FPA LAS LAA SLR.
  unfold A_dbStmt.BOUND_STACK_A in SPL, SSH, FPA.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  (* the twin *)
  destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4).
  pose proof R4 as (_ & (CHK & _) & _).
  assert (EST : ds_status ds2 = ds_status ds) by ZdTwinU.deq_eq DQ.
  assert (EWR : ds_wrap ds2 = ds_wrap ds) by ZdTwinU.deq_eq DQ.
  assert (ESS : ds_strstart ds2 = ds_strstart ds) by ZdTwinU.deq_eq DQ.
  assert (EWB : ds_w_bits ds2 = ds_w_bits ds) by ZdTwinU.deq_eq DQ.
  assert (EHB : ds_hash_bits ds2 = ds_hash_bits ds) by ZdTwinU.deq_eq DQ.
  assert (ELV : ds_level ds2 = ds_level ds) by ZdTwinU.deq_eq DQ.
  assert (EGZ : ds_gzhead ds2 = ds_gzhead ds) by ZdTwinU.deq_eq DQ.
  assert (EDB : LibRepA.def_blksA ds2 = LibRepA.def_blksA ds) by exact (ZdLiftKitA.def_blksA_deq _ _ DQ).
  assert (SAPX : ZdStmtA.stk_apartA L pv ds2 lo sp)
    by (unfold ZdStmtA.stk_apartA, ZdStmtA.strm_ivlsA in *; rewrite EDB; exact SAP).
  clear SAP. rename SAPX into SAP.
  destruct FPA as (RI & RS & RF & RV & RB). rewrite <- EDB in RB.
  pose proof (drk_status_ofL ds CHK) as SOK. rewrite <- EST in SOK.
  assert (H0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbn; unfold A_hookStmt.HOOK_HDR_A; lia).
  assert (ZA : 0 < ZRepA.hka_za ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZALLOC; lia).
  assert (ZF : 0 < ZRepA.hka_zf ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZFREE; lia).
  (* the representation's parts *)
  destruct SAt as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  destruct ZS as (CST & CZA & CZF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  destruct DI as (IWR & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & STI & STA & _ & _).
  rewrite PS in STI, STA.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof RG as (_ & _ & _ & RWR & RSS & RWB & RHB & RLV).
  pose proof BL as (GS & _).
  pose proof (ZdRepLawsA.in_def_blks ds2) as (IS & _).
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0.
  change ZdRepA.DS_SIZE_A with 5968 in GS, AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & _).
  apply Forall_cons_iff in AV as [AVS _]. cbn [fst snd] in AVS.
  pose proof (ZdLiftKit2A.grant_stkA _ L pv ds2 lo spz _ _ _ H0 SAP IS GS) as KS.
  assert (KV : pv >= spz \/ pv + 112 <= lo).
  { unfold ZdStmtA.stk_apartA, ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV.
    exact SV. }
  pose proof (ZdLiftKit2A.grant_sliceA RNG m _ L _ _ S _ H0 GS IS RB) as SLS.
  destruct (ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  destruct (ZdLiftKit2A.slice_atA RNG m pv 112 RV ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  destruct WR as (WS & _). change ZdRepA.DS_SIZE_A with 5968 in WS.
  pose proof SH as (SZP & SZS & _). rewrite PS in SZP. change ZdRepA.DS_SIZE_A with 5968 in SZS.
  (* the walk's geometry and footprint *)
  assert (GEO : A_dbF.adbA_geo spz lo pv S).
  { unfold A_dbF.adbA_geo. pose proof STA as STAu. unfold amem_rng, SHB in SAM, STAu |- *.
    split; [clear - SPL; lia|]. split; [exact SP16|]. split; [exact SP47|]. split; [clear - SPL LHM; lia|].
    split; [exact PV0|]. split; [exact PV8|]. split; [exact STAu|]. split; [clear - KV; lia|].
    split; [exact S0|]. split; [exact S8|]. split; [exact SAM|]. split; [clear - KS; lia|].
    split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact STI| exact LIH]. }
  assert (FP : A_dbF.adbA_fp RNG spz pv S).
  { unfold A_dbF.adbA_fp.
    split; [exact RI|]. split; [exact RF|]. split; [exact RgV|].
    split; [exact (ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
    split; [exact RgS|].
    exact (ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl). }
  (* the cells the walk reads *)
  assert (ZSc : rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 (ZRepA.hka_za ZRepA.HKA_FA));
                                             C8 (Z_to_bv 64 (ZRepA.hka_zf ZRepA.HKA_FA))]).
  { apply (rw_cells_consL m (pv + 56) (pv + 64)); [exact CST| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
    apply (rw_cells_consL m (pv + 64) (pv + 72)); [exact CZA| exact CZF| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
  assert (SCc : rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status ds2))]).
  { pose proof (cell_rw_C8S m S 0 _ (DS6a.ds6a_strm _ _ _ _ SC) WS eq_refl) as C0.
    rewrite Z.add_0_r, PS in C0.
    apply (rw_cells_consL m S (S + 8)); [exact C0| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
    exact (cell_rw_C4S m S 8 _ (DS6a.ds6a_status _ _ _ _ SC) WS eq_refl). }
  pose proof (cell_rw_C4S m S 48 _ (DS6a.ds6a_wrap _ _ _ _ SC) WS eq_refl) as CWR.
  pose proof (cell_rw_C8S m S 56 _ (ds6a_gzheadL _ _ _ _ SC) WS eq_refl) as CGZ.
  pose proof (cell_rw_C4S m S 84 _ (DS6a.ds6a_w_bits _ _ _ _ SC) WS eq_refl) as CWB.
  pose proof (cell_rw_C4S m S 136 _ (ds6a_hash_bitsL _ _ _ _ SC) WS eq_refl) as CHB.
  pose proof (cell_rw_C4S m S 172 _ (DS6a.ds6a_strstart _ _ _ _ SC) WS eq_refl) as CSS.
  pose proof (cell_rw_C4S m S 196 _ (DS6a.ds6a_level _ _ _ _ SC) WS eq_refl) as CLV.
  cbn [ds_wrap ds_gzhead ds_w_bits ds_hash_bits ds_strstart ds_level set_gzhead] in CWR, CGZ, CWB, CHB, CSS, CLV.
  (* the header id and its address *)
  assert (GZ' : (ds_gzhead ds = 0 /\ gh = 0) \/ (ds_gzhead ds <> 0 /\ HA (ds_gzhead ds) = Some gh /\ 0 < gh < 2 ^ 64)).
  { unfold ZRepA.gzh_addrA in GZ. rewrite EGZ in GZ. revert GZ.
    destruct (Z.eqb_spec (ds_gzhead ds) 0) as [E|E]; intros GZ; [left; split; assumption|].
    right. destruct GZ as (_ & G1 & G2). split; [exact E| split; assumption]. }
  assert (GHR : 0 <= gh < 2 ^ 64) by (destruct GZ' as [(_ & ->)|(_ & _ & G)]; lia).
  (* the user header: the walk's facts and the model's four shares *)
  assert (HDR : exists ex xl nm cm hc nbs cbs,
             (Z.abs (ds_wrap ds2) = 2 -> gh <> 0 -> A_dbF.adbA_hdr RNG m spz gh ex xl nm nbs cm cbs hc)
             /\ (Z.abs (ds_wrap ds) = 2 -> ds_gzhead ds <> 0 ->
                 (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) with
                  | Some _ => wrap32 (2 + wrap32 (gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))))
                  | None => 0 end) = (if ex =? 0 then 0 else (xl + 2) mod 2 ^ 32)
                 /\ gz_strlen1 (gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))) = ZdRawU.gz_strl nm nbs
                 /\ gz_strlen1 (gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)))
                    = ZdRawU.gz_strl cm cbs
                 /\ (if negb (gzh_hcrc (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) =? 0) then 2 else 0)
                    = (if hc =? 0 then 0 else 2))).
  { destruct GZ' as [(G0 & G1)|(G0 & G1 & G2)].
    - exists 0, 0, 0, 0, 0, [], []. split; intros _ X; exfalso; [exact (X G1)| exact (X G0)].
    - destruct (HN G0) as (HI & NN & NC).
      destruct (db_hdrA RNG m t LA HA (ds_gzhead ds) gh lo spz TR HI G1 NN NC LAS LAA ltac:(clear - SPL; lia))
        as (ex & xl & nm & cm & hc & nbs & cbs & H1 & H2 & H3 & H4 & H5).
      exists ex, xl, nm, cm, hc, nbs, cbs. split; [intros _ _; exact H1|].
      intros _ _. split; [exact H2|]. split; [exact H3|]. split; [exact H4| exact H5]. }
  destruct HDR as (ex & xl & nm & cm & hc & nbs & cbs & HDW & HDM).
  (* zlib 1.4 (                 ): deflateBound_z switches on |wrap|, so the header is read for wrap = 2 and for
     wrap = - 2 (the two premises above are on Z.abs);       's ZdModelU.deflateBound_gm_eq also asks for the wrapper
     length's range: at most 18 without a header, and with one the walk's header facts bound it *)
  assert (DWR : 0 <= ZdRawU.dwrap (ds_wrap ds) (ds_strstart ds) (ds_gzhead ds) ex xl nm nbs cm cbs hc < 2 ^ 33).
  { unfold ZdRawU.dwrap, ZdRawU.dwrap_nohdr.
    destruct (Z.eqb_spec (Z.abs (ds_wrap ds)) 2) as [A2|A2]; cbn [andb].
    - destruct (Z.eqb_spec (ds_gzhead ds) 0) as [G0|G0]; cbn [negb].
      + rewrite A2. cbn. lia.
      + assert (GH0 : gh <> 0) by (destruct GZ' as [(G & _)|(_ & _ & G)]; [contradiction| lia]).
        destruct (HDW ltac:(rewrite EWR; exact A2) GH0)
          as (_ & _ & _ & _ & _ & _ & _ & XLR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LNS).
        unfold ZdRawU.dwrap_hdr, ZdRawU.gz_strl.
        pose proof (Z.mod_pos_bound (xl + 2) (2 ^ 32) ltac:(lia)) as XB.
        (* speed (    ): 16 cases; each lia needs only the three range facts (48 s over the whole context) *)
        first [ clear - XLR LNS XB; destruct (ex =? 0), (nm =? 0), (cm =? 0), (hc =? 0); lia
              | destruct (ex =? 0), (nm =? 0), (cm =? 0), (hc =? 0); lia ].
    - destruct (Z.abs (ds_wrap ds) =? 0); [lia|].
      destruct (Z.abs (ds_wrap ds) =? 1); [destruct (ds_strstart ds =? 0); lia| lia]. }
  (* the result: the model's bound *)
  assert (ERES : A_dbStmt.dboundA t ds slen
                 = ZdRawU.dbound_res slen (ZdRawU.dwrap (ds_wrap ds2) (ds_strstart ds2) gh ex xl nm nbs cm cbs hc)
                     (ds_w_bits ds2) (ds_hash_bits ds2) (ds_level ds2)).
  { unfold A_dbStmt.dboundA.
    rewrite (ZdModelU.deflateBound_gm_eq _ ds slen ex xl nm cm hc nbs cbs CHK SLR DWR HDM).
    rewrite EWR, ESS, EWB, EHB, ELV. unfold ZdRawU.dwrap.
    replace (ds_gzhead ds =? 0) with (gh =? 0); [reflexivity|].
    destruct GZ' as [(-> & ->)|(G0 & _ & G2)]; [reflexivity|].
    rewrite (proj2 (Z.eqb_neq gh 0)) by lia. rewrite (proj2 (Z.eqb_neq _ 0) G0). reflexivity. }
  (* the walk *)
  match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end.
  rewrite ESP. change (Z_to_bv 64 A_dbStmt.A_DEFLATEBOUND) with (Z_to_bv 64 A_dbF.A_DB).
  apply (A_dbF.adb_walkA RNG F fc spz lo pv S slen QQ m (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA)
           (ds_status ds2) (ds_wrap ds2) (ds_strstart ds2) gh (ds_w_bits ds2) (ds_hash_bits ds2) (ds_level ds2)
           ex xl nm cm hc nbs cbs ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           GEO FP ST MI RTC ZSc SCc CWR CGZ CWB CHB CSS CLV SZP SZS ZA ZF SOK SLR ltac:(clear - IWR; lia) RSS GHR RWB RHB RLV HDW).
  intros m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 EY MU WM MI' RT' ST'.
  unfold QQ. rewrite <- ESP. cbv beta.
  exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, t5, t6, fc, m'.
  change (bv_unsigned sp) with spz.
  split; [rewrite EY, <- ERES; reflexivity|]. split; [exact FRM|].
  split.
  { rewrite ERES. unfold ZdRawU.dbound_res.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; apply Z.mod_pos_bound; lia. }
  split.
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (Hl & _).
    clear - Hl SPL. repeat split; try exact I; lia. }
  split; [exact WM|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
  unfold stk_shz0.
  exact (A_u32.shz0_munch psegs [(spz - 16, spz)] m m' (spz - 16) 16 ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia)
           ltac:(clear - SP47; lia) ltac:(clear; lia)
           ltac:(intros x Hx; cbn [outside]; clear - Hx LHM SPL; unfold SHB, HIGHMEM_LO in *; repeat split; try exact I; lia)
           SSH MU).
Qed.

End DbA.

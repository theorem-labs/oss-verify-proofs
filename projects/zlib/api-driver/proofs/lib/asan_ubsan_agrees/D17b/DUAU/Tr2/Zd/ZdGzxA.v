(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc17b 11c0bc22f37e302b107a530963a6ebe1 *)
(* reloc14 69c193dbf57269c1e96c9afaeed23a1c *)
(*              (W4 header form, GAP C,           ): the header record in deflate_run6agF's terms (DeflApiF6a's gzx_cellsA
   / gzx_apartA / DeflPremA.gzx_shA) from ZtRepA.trepA: DU/Zd/ZdGzxU on the ASan representation.
   - the record's cells and buffers ([gzx_cellsA_of_trepA]) from pc-inflate's ZtGzHdrA.trepA_gz_hdr and the NUL /
     extra_len facts;
   - the record's bytes outside every region a trep frame premise lets a call write ([gzx_frame_outA], the one-byte-change
     argument; the frame premise also asks wmono, which the one-byte change keeps);
   - the record's slices from the library arena's blocks ([gzx_shA_of]).
   Like ZtGzHdrA, the laws take `In id (map fst (zt_heads t))`. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtGzHdrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ZtRepA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

(** a 4-byte field read as its low 32 bits, an 8-byte one as itself (ZdGzxU's dd_ro4 / dd_ro8) *)
Lemma dd_ro4A : forall (m : mem) a v, ro_cells psegs m a [C4 (Z_to_bv 64 v)] ->
  MemRel.cell Segs6a.s6a_segs m a 4 (v mod 2 ^ 32).
Proof.
  intros m a v H. apply CellBridge.ro_cells_C4_cell in H. unfold Segs6a.s6a_segs.
  eapply SymAux.cell_mod; [exact H|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite Z.mod_mod by (apply Z.pow_nonzero; lia).
  rewrite Z.mod_mod_divide; [reflexivity | exists (2 ^ 32); reflexivity].
Qed.

Lemma dd_ro8A : forall (m : mem) a v, ro_cells psegs m a [C8 (Z_to_bv 64 v)] -> MemRel.cell Segs6a.s6a_segs m a 8 v.
Proof.
  intros m a v H. apply CellBridge.ro_cells_C8_cell in H. unfold Segs6a.s6a_segs.
  eapply SymAux.cell_mod; [exact H|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite Z.mod_mod by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

(** a header buffer's bytes as byte cells *)
Lemma dd_ro_bytesA : forall (m : mem) p (l : list Z), ro_cells psegs m p [zbytesA l] ->
  MemRel.cells Segs6a.s6a_segs m p 1 1 (zlength l) (buf_get l).
Proof.
  intros m p l H. apply ro_cells_bytes_at in H. cbn [cells_bytes cbytes zbytesA] in H. rewrite app_nil_r in H.
  exact (ZdDeflRepA.bytes_at_cellsA m p l H).
Qed.

(** a string that carries its NUL is longer than its NUL index *)
Lemma dd_nul_ltA : forall l, In 0 l -> (DeflPremA.nul_lenA l < length l)%nat.
Proof.
  induction l as [|b l IH]; intros H; [destruct H|]. cbn [DeflPremA.nul_lenA length].
  destruct (Z.eqb_spec b 0) as [E|E]; [lia|].
  destruct H as [H|H]; [exfalso; apply E; exact H|]. specialize (IH H). lia.
Qed.

Lemma dd_ptr_rangeA : forall (m : mem) p o, ZtGzHdrA.hdr_bufA m p o -> 0 <= p < 2 ^ 64.
Proof.
  intros m p [l|] H; cbn [ZtGzHdrA.hdr_bufA] in H; assert (P64 : 2 ^ 64 = 18446744073709551616) by reflexivity;
    [destruct H as (H1 & H2 & _); lia | subst p; lia].
Qed.

(** * the record's cells and buffers (ZdGzxU.gzx_cells_of_trep) *)
Theorem gzx_cellsA_of_trepA : forall (m : mem) t LA HA id G, trepA m t LA HA -> 0 < id ->
  In id (map fst (DslZlib.zt_heads t)) -> HA id = Some G ->
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  (forall l, gzh_name g = Some l -> In 0 l) -> (forall l, gzh_comment g = Some l -> In 0 l) ->
  (forall l, gzh_extra g = Some l -> Z.land (gzh_extra_len g) 65535 <= zlength l) ->
  exists E N C, DeflApiF6a.gzx_cellsA m G E N C g
    /\ obuf_ptrA HA (hkeyA id 1) (gzh_extra g) E /\ obuf_ptrA HA (hkeyA id 2) (gzh_name g) N
    /\ obuf_ptrA HA (hkeyA id 3) (gzh_comment g) C.
Proof.
  intros m t LA HA id G TR Pid Hin HG g NN NC XL.
  destruct (ZtGzHdrA.trepA_gz_hdr m t LA HA id G TR Pid Hin HG) as (G0 & G8 & G256 & ex & nm & cm & R1 & R2 & R3 & R4
    & R5 & R6 & R7 & R8 & HE & HN & HC & PE & PN & PC & T1 & T2 & T3 & T4 & T5).
  fold g in R1, R2, R3, R5, R8, HE, HN, HC, PE, PN, PC, T1, T2, T3, T4, T5.
  pose proof (dd_ptr_rangeA m ex _ HE) as Rex. pose proof (dd_ptr_rangeA m nm _ HN) as Rnm.
  pose proof (dd_ptr_rangeA m cm _ HC) as Rcm.
  assert (P16 : 2 ^ 16 = 65536) by reflexivity. assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
  assert (P64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
  assert (P8 : 2 ^ 8 = 256) by reflexivity.
  exists ex, nm, cm. split; [| split; [exact PE | split; [exact PN | exact PC]]].
  unfold DeflApiF6a.gzx_cellsA.
  split; [lia|]. split; [lia|]. split; [exact G8|].
  split; [pose proof (dd_ro4A m _ _ R1) as X; rewrite Z.add_0_r in X; exact X|]. split; [lia|].
  split; [exact (dd_ro8A m _ _ R2)|]. split; [exact T1|].
  split; [exact (dd_ro4A m _ _ R3)|].
  split; [exact (dd_ro8A m _ _ R4)|]. split; [exact Rex|].
  split; [pose proof (dd_ro4A m _ _ R5) as X; rewrite Z.mod_small in X by lia; exact X|]. split; [lia|].
  split; [exact (dd_ro8A m _ _ R6)|]. split; [exact Rnm|].
  split; [exact (dd_ro8A m _ _ R7)|]. split; [exact Rcm|].
  split; [exact (dd_ro4A m _ _ R8)|]. split; [lia|].
  split; [| split].
  - unfold DeflApiF6a.gzx_bufA. revert HE PE. destruct (gzh_extra g) as [l|] eqn:Ex; intros HE PE;
      cbn [ZtGzHdrA.hdr_bufA] in HE; cbn [obuf_ptrA] in PE; cbv iota; [| exact HE].
    destruct HE as (P0 & Btop & RC & BR).
    pose proof (XL l eq_refl) as Xl.
    split; [exact P0|]. split; [unfold zlength in Xl; lia|]. split.
    + intros i Hi. exact (dd_ro_bytesA m ex l RC i ltac:(lia)).
    + intros i Hi. unfold buf_get. apply (proj1 (Forall_forall _ _) BR). apply nth_In. unfold zlength in Xl. lia.
  - unfold DeflApiF6a.gzx_strA. revert HN PN. destruct (gzh_name g) as [l|] eqn:En; intros HN PN;
      cbn [ZtGzHdrA.hdr_bufA] in HN; cbn [obuf_ptrA] in PN; cbv iota; [| exact HN].
    destruct HN as (P0 & Btop & RC & BR).
    pose proof (dd_nul_ltA l (NN l eq_refl)) as Nl.
    split; [exact P0|]. split; [lia|]. split.
    + intros i Hi. exact (dd_ro_bytesA m nm l RC i ltac:(unfold zlength; lia)).
    + intros i Hi. unfold buf_get. apply (proj1 (Forall_forall _ _) BR). apply nth_In. lia.
  - unfold DeflApiF6a.gzx_strA. revert HC PC. destruct (gzh_comment g) as [l|] eqn:Ec; intros HC PC;
      cbn [ZtGzHdrA.hdr_bufA] in HC; cbn [obuf_ptrA] in PC; cbv iota; [| exact HC].
    destruct HC as (P0 & Btop & RC & BR).
    pose proof (dd_nul_ltA l (NC l eq_refl)) as Nl.
    split; [exact P0|]. split; [lia|]. split.
    + intros i Hi. exact (dd_ro_bytesA m cm l RC i ltac:(unfold zlength; lia)).
    + intros i Hi. unfold buf_get. apply (proj1 (Forall_forall _ _) BR). apply nth_In. lia.
Qed.

(** * the one-byte-change argument (ZdGzxU's dd_frame_pin / dd_frame_cell / gzx_frame_out), with wmono *)
Lemma dd_outside_decA : forall W x, outside W x \/ ~ outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [O|N]; [| right; intros [_ O']; exact (N O')].
  destruct (Z_le_gt_dec lo x) as [L1|L1]; [destruct (Z_lt_ge_dec x hi) as [L2|L2]|].
  - right. intros [C _]. apply C. lia.
  - left. split; [lia| exact O].
  - left. split; [lia| exact O].
Qed.

Lemma dd_frame_pinA : forall (m : mem) W (P : mem -> Prop) x (b : byte),
  (forall m' : mem, munch W m m' -> wmono psegs m m' -> P m') ->
  (forall m' : mem, P m' -> mrd psegs m' (wa x) = Some b) ->
  0 <= x < 2 ^ 64 -> outside W x.
Proof.
  intros m W P x b HF HP Hx. destruct (dd_outside_decA W x) as [O|N]; [exact O|]. exfalso.
  pose (b' := if Z.eqb (bv_unsigned b) 0 then Z_to_bv 8 1 else Z_to_bv 8 0).
  pose (m' := fun y : word => if Z.eqb (bv_unsigned y) x then Some b' else m y).
  assert (MU : munch W m m').
  { intros y Oy. unfold m'. destruct (Z.eqb_spec (bv_unsigned y) x) as [E|E]; [| reflexivity].
    exfalso. apply N. rewrite <- E. exact Oy. }
  assert (WM : wmono psegs m m').
  { intros y Hy. unfold wview in *. unfold m'. destruct (Z.eqb_spec (bv_unsigned y) x) as [E|E];
      [discriminate | exact Hy]. }
  pose proof (HP m' (HF m' MU WM)) as R. unfold mrd, m' in R. cbv beta in R.
  rewrite (wa_unsigned x Hx), Z.eqb_refl in R.
  cbv iota in R. injection R as R. apply (f_equal (@bv_unsigned 8)) in R. unfold b' in R. revert R.
  destruct (Z.eqb_spec (bv_unsigned b) 0) as [E|E]; intros R.
  - rewrite E in R. change (1 = 0) in R. discriminate R.
  - change (0 = bv_unsigned b) in R. apply E. symmetry. exact R.
Qed.

Lemma dd_frame_cellA : forall (m : mem) W (P : mem -> Prop) a c,
  (forall m' : mem, munch W m m' -> wmono psegs m m' -> P m') -> P m ->
  (forall m' : mem, P m' -> ro_cells psegs m' a [c]) ->
  forall i, (i < length (cbytes c))%nat -> outside W (a + Z.of_nat i).
Proof.
  intros m W P a c HF Pm HP i Hi.
  assert (Hi' : (i < length (cells_bytes [c]))%nat) by (cbn [cells_bytes]; rewrite app_nil_r; exact Hi).
  destruct (nth_error (cells_bytes [c]) i) as [b|] eqn:Eb; [| apply nth_error_None in Eb; lia].
  pose proof (ro_cells_bytes_at _ _ _ _ (HP m Pm)) as (A0 & A1 & _).
  apply (dd_frame_pinA m W P (a + Z.of_nat i) b HF); [| lia].
  intros m' Pm'. destruct (ro_cells_bytes_at _ _ _ _ (HP m' Pm')) as (_ & _ & R). rewrite (R i Hi'). exact Eb.
Qed.

(** the pointer a header field holds, as the table files it *)
Definition dd_ptrA (HA : Z -> option Z) (key : Z) (o : option (list Z)) : Z :=
  match o with None => 0 | Some _ => match HA key with Some p => p | None => 0 end end.
Lemma dd_ptr_eqA : forall HA key o p, obuf_ptrA HA key o p -> p = dd_ptrA HA key o.
Proof. intros HA key [l|] p H; cbn [obuf_ptrA dd_ptrA] in *; [rewrite H; reflexivity | exact H]. Qed.

(** the record: the eight cells deflate() reads and its three buffers lie outside every region a trep frame premise
    lets the call write *)
Theorem gzx_frame_outA : forall (m : mem) t LA HA W id G,
  trepA m t LA HA -> (forall m' : mem, munch W m m' -> wmono psegs m m' -> trepA m' t LA HA) -> 0 < id ->
  In id (map fst (DslZlib.zt_heads t)) -> HA id = Some G ->
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  (forall off w i, In (off, w) DeflApiF6a.gzx_rcellsA -> 0 <= i < w -> outside W (G + off + i))
  /\ (forall l p, gzh_extra g = Some l -> HA (hkeyA id 1) = Some p -> forall i, 0 <= i < Z.of_nat (length l) ->
        outside W (p + i))
  /\ (forall l p, gzh_name g = Some l -> HA (hkeyA id 2) = Some p -> forall i, 0 <= i < Z.of_nat (length l) ->
        outside W (p + i))
  /\ (forall l p, gzh_comment g = Some l -> HA (hkeyA id 3) = Some p -> forall i, 0 <= i < Z.of_nat (length l) ->
        outside W (p + i)).
Proof.
  intros m t LA HA W id G TR HF Pid Hin HG g.
  assert (GET : forall m', trepA m' t LA HA ->
    ro_cells psegs m' (G + 0) [C4 (Z_to_bv 64 (gzh_text g))]
    /\ ro_cells psegs m' (G + 8) [C8 (Z_to_bv 64 (gzh_time g))]
    /\ ro_cells psegs m' (G + 20) [C4 (Z_to_bv 64 (gzh_os g))]
    /\ ro_cells psegs m' (G + 24) [C8 (Z_to_bv 64 (dd_ptrA HA (hkeyA id 1) (gzh_extra g)))]
    /\ ro_cells psegs m' (G + 32) [C4 (Z_to_bv 64 (gzh_extra_len g))]
    /\ ro_cells psegs m' (G + 40) [C8 (Z_to_bv 64 (dd_ptrA HA (hkeyA id 2) (gzh_name g)))]
    /\ ro_cells psegs m' (G + 56) [C8 (Z_to_bv 64 (dd_ptrA HA (hkeyA id 3) (gzh_comment g)))]
    /\ ro_cells psegs m' (G + 68) [C4 (Z_to_bv 64 (gzh_hcrc g))]
    /\ ZtGzHdrA.hdr_bufA m' (dd_ptrA HA (hkeyA id 1) (gzh_extra g)) (gzh_extra g)
    /\ ZtGzHdrA.hdr_bufA m' (dd_ptrA HA (hkeyA id 2) (gzh_name g)) (gzh_name g)
    /\ ZtGzHdrA.hdr_bufA m' (dd_ptrA HA (hkeyA id 3) (gzh_comment g)) (gzh_comment g)).
  { intros m' T'. destruct (ZtGzHdrA.trepA_gz_hdr m' t LA HA id G T' Pid Hin HG) as (_ & _ & _ & ex & nm & cm & R1 & R2
      & R3 & R4 & R5 & R6 & R7 & R8 & HE & HN & HC & PE & PN & PC & _).
    rewrite (dd_ptr_eqA _ _ _ _ PE) in R4, HE. rewrite (dd_ptr_eqA _ _ _ _ PN) in R6, HN.
    rewrite (dd_ptr_eqA _ _ _ _ PC) in R7, HC.
    exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj HE (conj HN HC)))))))))). }
  assert (FLD : forall a c, (forall m', trepA m' t LA HA -> ro_cells psegs m' a [c]) ->
     (length (cbytes c) = 4 \/ length (cbytes c) = 8)%nat ->
     forall w i, Z.of_nat (length (cbytes c)) = w -> 0 <= i < w -> outside W (a + i)).
  { intros a c HP Lc w i Ew Hi. pose proof (dd_frame_cellA m W (fun m' => trepA m' t LA HA) a c HF TR HP (Z.to_nat i)
      ltac:(lia)) as O. rewrite Z2Nat.id in O by lia. exact O. }
  assert (BUF : forall o p l, (forall m', trepA m' t LA HA -> ZtGzHdrA.hdr_bufA m' p o) -> o = Some l ->
     forall i, 0 <= i < Z.of_nat (length l) -> outside W (p + i)).
  { intros o p l HP Eo i Hi. subst o.
    assert (HP' : forall m', trepA m' t LA HA -> ro_cells psegs m' p [zbytesA l])
      by (intros m' T'; pose proof (HP m' T') as H; cbn [ZtGzHdrA.hdr_bufA] in H; exact (proj1 (proj2 (proj2 H)))).
    pose proof (ro_cells_bytes_at _ _ _ _ (HP' m TR)) as (A0 & A1 & _).
    cbn [cells_bytes cbytes zbytesA] in A1. rewrite app_nil_r, length_map in A1.
    destruct (nth_error (cells_bytes [zbytesA l]) (Z.to_nat i)) as [b|] eqn:Eb.
    2:{ apply nth_error_None in Eb. cbn [cells_bytes cbytes zbytesA] in Eb. rewrite app_nil_r, length_map in Eb. lia. }
    apply (dd_frame_pinA m W (fun m' => trepA m' t LA HA) (p + i) b HF); [| lia].
    intros m' T'. destruct (ro_cells_bytes_at _ _ _ _ (HP' m' T')) as (_ & _ & R).
    replace (p + i) with (p + Z.of_nat (Z.to_nat i)) by lia. rewrite R; [exact Eb|].
    cbn [cells_bytes cbytes zbytesA]. rewrite app_nil_r, length_map. lia. }
  split; [| split; [| split]].
  - intros off w i Hin' Hi. unfold DeflApiF6a.gzx_rcellsA in Hin'.
    destruct Hin' as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; injection E as <- <-.
    + exact (FLD (G + 0) _ (fun m' T' => proj1 (GET m' T')) ltac:(left; cbn [cbytes]; apply length_le4) 4 i
               ltac:(cbn [cbytes]; rewrite length_le4; reflexivity) Hi).
    + exact (FLD (G + 8) _ (fun m' T' => proj1 (proj2 (GET m' T'))) ltac:(right; cbn [cbytes]; apply length_le8) 8 i
               ltac:(cbn [cbytes]; rewrite length_le8; reflexivity) Hi).
    + exact (FLD (G + 20) _ (fun m' T' => proj1 (proj2 (proj2 (GET m' T')))) ltac:(left; cbn [cbytes]; apply length_le4)
               4 i ltac:(cbn [cbytes]; rewrite length_le4; reflexivity) Hi).
    + exact (FLD (G + 24) _ (fun m' T' => proj1 (proj2 (proj2 (proj2 (GET m' T')))))
               ltac:(right; cbn [cbytes]; apply length_le8) 8 i ltac:(cbn [cbytes]; rewrite length_le8; reflexivity) Hi).
    + exact (FLD (G + 32) _ (fun m' T' => proj1 (proj2 (proj2 (proj2 (proj2 (GET m' T'))))))
               ltac:(left; cbn [cbytes]; apply length_le4) 4 i ltac:(cbn [cbytes]; rewrite length_le4; reflexivity) Hi).
    + exact (FLD (G + 40) _ (fun m' T' => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (GET m' T')))))))
               ltac:(right; cbn [cbytes]; apply length_le8) 8 i ltac:(cbn [cbytes]; rewrite length_le8; reflexivity) Hi).
    + exact (FLD (G + 56) _ (fun m' T' => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (GET m' T'))))))))
               ltac:(right; cbn [cbytes]; apply length_le8) 8 i ltac:(cbn [cbytes]; rewrite length_le8; reflexivity) Hi).
    + exact (FLD (G + 68) _ (fun m' T' => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (GET m' T')))))))))
               ltac:(left; cbn [cbytes]; apply length_le4) 4 i ltac:(cbn [cbytes]; rewrite length_le4; reflexivity) Hi).
  - intros l p El Hp i Hi.
    assert (Ep : p = dd_ptrA HA (hkeyA id 1) (gzh_extra g)) by (unfold dd_ptrA; rewrite El, Hp; reflexivity).
    subst p. exact (BUF _ _ l (fun m' T' => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
                     (GET m' T')))))))))) El i Hi).
  - intros l p El Hp i Hi.
    assert (Ep : p = dd_ptrA HA (hkeyA id 2) (gzh_name g)) by (unfold dd_ptrA; rewrite El, Hp; reflexivity).
    subst p. exact (BUF _ _ l (fun m' T' => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
                     (GET m' T'))))))))))) El i Hi).
  - intros l p El Hp i Hi.
    assert (Ep : p = dd_ptrA HA (hkeyA id 3) (gzh_comment g)) by (unfold dd_ptrA; rewrite El, Hp; reflexivity).
    subst p. exact (BUF _ _ l (fun m' T' => proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
                     (GET m' T'))))))))))) El i Hi).
Qed.

(** * the record in the library arena's blocks *)
Lemma pay_arena_inA : forall (LA : list ablk3) blk, In blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) ->
  In blk LA.
Proof.
  intros LA blk H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA in H.
  rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H.
Qed.

Lemma in_arena_blkA : forall (LA : list ablk3) P n, LibRepA.in_lib_arenaA LA P n ->
  exists blk, In blk LA /\ snd (fst blk) + 16 = P /\ 16 + n <= snd blk.
Proof.
  intros LA P n (blk & Hb & EP & En). exists blk. split; [exact (pay_arena_inA LA blk Hb)|].
  unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size in *. split; lia.
Qed.

(** the struct and each buffer of a header the table holds lie in arena blocks *)
Theorem gzx_arenaA : forall (m : mem) t LA HA id G, trepA m t LA HA -> In id (map fst (DslZlib.zt_heads t)) ->
  HA id = Some G ->
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  LibRepA.in_lib_arenaA LA G 80
  /\ (forall l, gzh_extra g = Some l -> exists p, HA (hkeyA id 1) = Some p /\ LibRepA.in_lib_arenaA LA p (Z.of_nat (length l)))
  /\ (forall l, gzh_name g = Some l -> exists p, HA (hkeyA id 2) = Some p /\ LibRepA.in_lib_arenaA LA p (Z.of_nat (length l)))
  /\ (forall l, gzh_comment g = Some l ->
        exists p, HA (hkeyA id 3) = Some p /\ LibRepA.in_lib_arenaA LA p (Z.of_nat (length l))).
Proof.
  intros m t LA HA id G (IH & WR & HR & ND & VP & RA & IB & VR & NDV) Hin HG. cbv zeta.
  destruct (ZtGzHdrA.hd_splitA (DslZlib.zt_heads t) id gz_header_zero Hin) as (pre & g & post & EH & _ & EL & _).
  rewrite EL.
  assert (HE : head_repA m LA HA (id, g))
    by (apply (proj1 (Forall_forall _ _) HR); rewrite EH; apply in_or_app; right; left; reflexivity).
  destruct HE as (_ & (s & Hs & IA & _) & OE & ON & OC).
  rewrite HG in Hs. injection Hs as <-.
  split; [exact IA|].
  split; [| split].
  - intros l El. rewrite El in OE. destruct OE as (p & Hp & IAp & _). exists p. split; [exact Hp | exact IAp].
  - intros l El. rewrite El in ON. destruct ON as (p & Hp & IAp & _). exists p. split; [exact Hp | exact IAp].
  - intros l El. rewrite El in OC. destruct OC as (p & Hp & IAp & _). exists p. split; [exact Hp | exact IAp].
Qed.

(** a sub-range of an arena block's payload, as aslice_okA (the block's slice facts) *)
Lemma arena_asliceA : forall RNG (m : mem) (LA : list ablk3) P n k,
  (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  LibRepA.in_lib_arenaA LA P n -> 0 < k <= n -> DeflPremA.aslice_okA m RNG P k.
Proof.
  intros RNG m LA P n k SL IA Hk. destruct (in_arena_blkA LA P n IA) as (blk & Hb & EP & En).
  pose proof (SL blk Hb) as S. unfold DeflPremA.aslice_okA.
  exact (ZdLiftKit2A.slice_atA RNG m P k (ZdLiftKit2A.slice_subA RNG m _ _ P k S ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.

Lemma arena_rng0A : forall RNG (m : mem) (LA : list ablk3) P n,
  (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  LibRepA.in_lib_arenaA LA P n -> 0 <= n -> rng RNG P 0.
Proof.
  intros RNG m LA P n SL IA Hn. destruct (in_arena_blkA LA P n IA) as (blk & Hb & EP & En).
  pose proof (SL blk Hb) as S.
  destruct (ZdLiftKit2A.slice_atA RNG m _ _ S ltac:(lia)) as (_ & _ & R & _).
  apply (rng_sub RNG (snd (fst blk)) (snd blk)); [exact R | lia | lia].
Qed.

(** * the record's slices (DeflPremA.gzx_shA) from the arena blocks' slices *)
Theorem gzx_shA_of : forall RNG (m : mem) t LA HA id G E N C, trepA m t LA HA ->
  In id (map fst (DslZlib.zt_heads t)) -> HA id = Some G ->
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  obuf_ptrA HA (hkeyA id 1) (gzh_extra g) E -> obuf_ptrA HA (hkeyA id 2) (gzh_name g) N ->
  obuf_ptrA HA (hkeyA id 3) (gzh_comment g) C ->
  (forall l, gzh_name g = Some l -> In 0 l) -> (forall l, gzh_comment g = Some l -> In 0 l) ->
  (forall l, gzh_extra g = Some l -> Z.land (gzh_extra_len g) 65535 <= zlength l) ->
  (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  DeflPremA.gzx_shA m RNG G E N C g.
Proof.
  intros RNG m t LA HA id G E N C TR Hin HG g PE PN PC NN NC XL SL.
  destruct (gzx_arenaA m t LA HA id G TR Hin HG) as (IAG & IAE & IAN & IAC). fold g in IAE, IAN, IAC.
  unfold DeflPremA.gzx_shA.
  split; [exact (arena_asliceA RNG m LA G 80 80 SL IAG ltac:(lia))|].
  split; [| split; [| split]].
  - intros HE0 HX. revert PE. destruct (gzh_extra g) as [l|] eqn:El; cbn [obuf_ptrA]; intros PE; [| exfalso; exact (HE0 PE)].
    destruct (IAE l eq_refl) as (p & Hp & IAp). rewrite PE in Hp. injection Hp as <-.
    pose proof (XL l eq_refl) as Xl. unfold zlength in Xl.
    exact (arena_asliceA RNG m LA E (Z.of_nat (length l)) (Z.land (gzh_extra_len g) 65535) SL IAp ltac:(lia)).
  - intros l El. rewrite El in PN. cbn [obuf_ptrA] in PN.
    destruct (IAN l El) as (p & Hp & IAp). rewrite PN in Hp. injection Hp as <-.
    pose proof (dd_nul_ltA l (NN l El)) as Nl.
    exact (arena_asliceA RNG m LA N (Z.of_nat (length l)) (Z.of_nat (DeflPremA.nul_lenA l) + 1) SL IAp ltac:(lia)).
  - intros l El. rewrite El in PC. cbn [obuf_ptrA] in PC.
    destruct (IAC l El) as (p & Hp & IAp). rewrite PC in Hp. injection Hp as <-.
    pose proof (dd_nul_ltA l (NC l El)) as Nl.
    exact (arena_asliceA RNG m LA C (Z.of_nat (length l)) (Z.of_nat (DeflPremA.nul_lenA l) + 1) SL IAp ltac:(lia)).
  - intros HE0. revert PE. destruct (gzh_extra g) as [l|] eqn:El; cbn [obuf_ptrA]; intros PE; [| exfalso; exact (HE0 PE)].
    destruct (IAE l eq_refl) as (p & Hp & IAp). rewrite PE in Hp. injection Hp as <-.
    exact (arena_rng0A RNG m LA E (Z.of_nat (length l)) SL IAp ltac:(lia)).
Qed.

(** * the record apart from the run's regions (DeflApiF6a.gzx_apartA) *)

(** an arena byte is outside the fake region and its shadow, when the arena's blocks lie apart from the fake region *)
Lemma arena_byte_not_fakeA : forall RNG (m : mem) (LA : list ablk3) L y,
  (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  Forall (fun blk => snd (fst blk) + snd blk <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= snd (fst blk))
         LA ->
  ABase.AIMG_HI <= ABase.al_fake L -> ABase.al_fake L + AFake_iface.FAKESZ <= 2^47 ->
  (exists blk, In blk LA /\ snd (fst blk) <= y < snd (fst blk) + snd blk) ->
  ~ MemRel.in_franges (FrameA.fake_out L) y.
Proof.
  intros RNG m LA L y SL FKA FH FT (blk & Hb & Hy) Hin.
  rewrite Forall_forall in FKA. pose proof (FKA blk Hb) as FB. cbv beta in FB.
  destruct (ZdLiftKit2A.slice_atA RNG m y 1 (ZdLiftKit2A.slice_subA RNG m _ _ y 1 (SL blk Hb) ltac:(lia) ltac:(lia))
              ltac:(lia)) as (_ & (AM & _) & _).
  unfold FrameA.fake_out in Hin. cbn [MemRel.in_franges] in Hin.
  destruct Hin as [H|[H|[]]].
  - clear - H FB Hy. lia.
  - clear - H AM FH FT. unfold amem_rng, HIGHMEM_LO, shadow_of, SHB, ABase.AIMG_HI, AFake_iface.FAKESZ in *.
    rewrite Z.shiftr_div_pow2 in H by lia. change (2 ^ 3) with 8 in H.
    assert (F1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi / 8 <= ABase.al_fake L / 8) by (apply Z.div_le_mono; lia).
    assert (F2 : ABase.al_fake L / 8 <= (2 ^ 47 - 11571200) / 8) by (apply Z.div_le_mono; lia).
    (* AU (         ): the image top's quotient computed from the AU name (the 11-15 numeral was the Both image's) *)
    let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi / 8) in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi / 8) with v in F1.
    change ((2 ^ 47 - 11571200) / 8) with 17592184598016 in F2.
    (* AU (         ): FAKESZ / 8 computed, not written (its decimal lies in the image span; addr-audit      ) *)
    let q := eval vm_compute in (11571200 / 8) in change (11571200 / 8) with q in H. lia.
Qed.

(** the record's bytes (cells and buffers) lie outside the run's regions, given: the run's regions other than the fake
    region inside W (the frame premise's set), the arena apart from the fake region and below the stack window *)
Theorem gzx_apartA_of : forall RNG (m : mem) t LA HA id G E N C W S p zp X0 sp K L,
  trepA m t LA HA -> (forall m' : mem, munch W m m' -> wmono psegs m m' -> trepA m' t LA HA) -> 0 < id ->
  In id (map fst (DslZlib.zt_heads t)) -> HA id = Some G ->
  let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
  obuf_ptrA HA (hkeyA id 1) (gzh_extra g) E -> obuf_ptrA HA (hkeyA id 2) (gzh_name g) N ->
  obuf_ptrA HA (hkeyA id 3) (gzh_comment g) C ->
  (forall l, gzh_name g = Some l -> In 0 l) -> (forall l, gzh_comment g = Some l -> In 0 l) ->
  (forall l, gzh_extra g = Some l -> Z.land (gzh_extra_len g) 65535 <= zlength l) ->
  (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  Forall (fun blk => snd (fst blk) + snd blk <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= snd (fst blk))
         LA ->
  Forall (fun blk => snd (fst blk) + snd blk < sp - K) LA ->
  ABase.AIMG_HI <= ABase.al_fake L -> ABase.al_fake L + AFake_iface.FAKESZ <= 2^47 ->
  (forall x, MemRel.in_franges (DeflApiF6a.gzx_regionsA S p zp X0 sp K L) x ->
     ~ MemRel.in_franges (FrameA.fake_out L) x -> ~ outside W x) ->
  DeflApiF6a.gzx_apartA S p zp X0 sp K L G E N C g.
Proof.
  intros RNG m t LA HA id G E N C W S p zp X0 sp K L TR HF Pid Hin HG g PE PN PC NN NC XL SL FKA STA FH FT RW.
  destruct (gzx_frame_outA m t LA HA W id G TR HF Pid Hin HG) as (OR & OE & ON & OC). fold g in OE, ON, OC.
  destruct (gzx_arenaA m t LA HA id G TR Hin HG) as (IAG & IAE & IAN & IAC). fold g in IAE, IAN, IAC.
  (* a byte of an arena block outside W misses every region *)
  assert (BY : forall y, (exists blk, In blk LA /\ snd (fst blk) <= y < snd (fst blk) + snd blk) -> outside W y ->
                 ~ MemRel.in_franges (DeflApiF6a.gzx_regionsA S p zp X0 sp K L) y).
  { intros y Hy Oy Hr. pose proof (arena_byte_not_fakeA RNG m LA L y SL FKA FH FT Hy) as NF.
    exact (RW y Hr NF Oy). }
  assert (INB : forall P n k, LibRepA.in_lib_arenaA LA P n -> 0 <= k < n ->
                  exists blk, In blk LA /\ snd (fst blk) <= P + k < snd (fst blk) + snd blk).
  { intros P n k IA Hk. destruct (in_arena_blkA LA P n IA) as (blk & Hb & EP & En). exists blk. split; [exact Hb | lia]. }
  unfold DeflApiF6a.gzx_apartA.
  split; [| split; [| split; [| split]]].
  - intros o w How y Hy. pose proof (OR o w (y - G - o) How ltac:(lia)) as O.
    replace (G + o + (y - G - o)) with y in O by lia.
    assert (Ho : 0 <= o /\ o + w <= 80).
    { unfold DeflApiF6a.gzx_rcellsA in How. cbn [In] in How.
      destruct How as [E'|[E'|[E'|[E'|[E'|[E'|[E'|[E'|[]]]]]]]]]; injection E' as <- <-; lia. }
    apply (BY y); [| exact O]. replace y with (G + (y - G)) by lia. apply (INB G 80); [exact IAG | lia].
  - intros HE0 y Hy. revert PE. destruct (gzh_extra g) as [l|] eqn:El; cbn [obuf_ptrA]; intros PE;
      [| exfalso; exact (HE0 PE)].
    pose proof (XL l eq_refl) as Xl. unfold zlength in Xl.
    destruct (IAE l eq_refl) as (p0 & Hp & IAp). rewrite PE in Hp. injection Hp as <-.
    pose proof (OE l E eq_refl PE (y - E) ltac:(lia)) as O. replace (E + (y - E)) with y in O by lia.
    apply (BY y); [| exact O]. replace y with (E + (y - E)) by lia. apply (INB E _ _ IAp). lia.
  - intros l El y Hy. rewrite El in PN. cbn [obuf_ptrA] in PN.
    pose proof (dd_nul_ltA l (NN l El)) as Nl.
    destruct (IAN l El) as (p0 & Hp & IAp). rewrite PN in Hp. injection Hp as <-.
    pose proof (ON l N El PN (y - N) ltac:(lia)) as O. replace (N + (y - N)) with y in O by lia.
    apply (BY y); [| exact O]. replace y with (N + (y - N)) by lia. apply (INB N _ _ IAp). lia.
  - intros l El y Hy. rewrite El in PC. cbn [obuf_ptrA] in PC.
    pose proof (dd_nul_ltA l (NC l El)) as Nl.
    destruct (IAC l El) as (p0 & Hp & IAp). rewrite PC in Hp. injection Hp as <-.
    pose proof (OC l C El PC (y - C) ltac:(lia)) as O. replace (C + (y - C)) with y in O by lia.
    apply (BY y); [| exact O]. replace y with (C + (y - C)) by lia. apply (INB C _ _ IAp). lia.
  - intros HE0. left. revert PE. destruct (gzh_extra g) as [l|] eqn:El; cbn [obuf_ptrA]; intros PE;
      [| exfalso; exact (HE0 PE)].
    destruct (IAE l eq_refl) as (p0 & Hp & IAp). rewrite PE in Hp. injection Hp as <-.
    destruct (in_arena_blkA LA E _ IAp) as (blk & Hb & EP & En).
    rewrite Forall_forall in STA. pose proof (STA blk Hb) as SB. cbv beta in SB. lia.
Qed.

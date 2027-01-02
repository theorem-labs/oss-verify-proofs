(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/F_aqcrs.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; FrameShA is NOT ported to AU (                     ): its Require is re-pointed to the placed AU D17b.DUAU.Tr2.AsanW ARepFrame, AU's     home of shad_div (same statement and proof;                       ). REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* reloc14 f877f687e2f3f67dda6108645045d2c5 *)
(* mmap-port (the reuse walks,          ; r6,          ): W5s, QuarantineCallback::Recycle on a secondary chunk,
   against ARecycleS r6's qcrs_stmtA (=           's ADorecC.qcrs_stmtA6: r5b's with (g), (i) RSEC cs RNG,
   (j) no chunk-bytes clause, (k) arelro m, (p) the stats array), with W8 (r6's lda_stmtA) as the tail call's
   contract. On this binary Recycle skips the CAS and the poisoning for a secondary
   chunk (the FromPrimary guard): GetBlockBegin under the spin lock, the thread's stats, then the tail call. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP ARepKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout AHeapP ASec ASecFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARecycleS F_aensure F_aalloc3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*                addr! for the image top (as ARefillP) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepFrame.   (*               (   , as ARefillP): shad_div, which 11-15 took from ARepFrame *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_F_aqcrs () := KReplay.lz_vm "##L>I<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25AsanW5ABase7alayout00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C9!vHZ3Lib5Frame3ivlC!w7o9F_aensure8m3_cells!u=25Logic3and00!tItpoison<!s,%!tM%!t2p7F_ammap:rmap!t-&!wL_4Step8rw!tyv4AImg5asegs!{9>Z!zlI1K!zJA2I!zJ`Cells4cell00K!spk4C!~K@7Z_to_bv!uPB1!t^l2!wM@1C!#5Nt5ATP88!u7l!tqw4ATSD!s~v6al_ctxC56Stdlib6ZArith6BinInt1Z3add!uEwal_t!s~v<al_space_beg!#3x[4Spec8AsanCtrl<K_SPACE_SIZE!#9Be5munch!sogwmonoI!|<?0!xG<2le!#9g72or!#;xg=disjoint_fromK!#:z;1!t:fB!#8g&_transport!un<6of_nat!#4|;3nat!#41-!sE71I4!t+&9micromega:ZM!s1';!tA%!uB$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#A~<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!{482eq01!va=bool!#G[-!sF81I!t$;0!ttA=!tt0C!yk<4find!wCE3!z7F6C!#;vd:!}l%size".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** GetBlockBegin's search: the largest array entry at or below p (0 when none) *)
Definition nle (p acc : Z) (l : list Z) : Z := fold_left (fun a x => if (x <=? p) && (a <? x) then x else a) l acc.

Lemma nle_app1 : forall p acc l x, nle p acc (l ++ [x]) = (if (x <=? p) && (nle p acc l <? x) then x else nle p acc l).
Proof. intros p acc l x. unfold nle. rewrite fold_left_app. reflexivity. Qed.

(** the search finds y when y is in the list at or below p and every entry at or below p is at most y *)
Lemma nle_max : forall p y l acc, (In y l \/ acc = y) -> acc <= y -> y <= p -> (forall x, In x l -> x <= p -> x <= y) ->
  nle p acc l = y.
Proof.
  intros p y l. induction l as [|x l IH]; intros acc HY HA HP HX; cbn [nle fold_left].
  - destruct HY as [[]| ->]. reflexivity.
  - apply IH.
    + destruct HY as [[<-| HIn]| <-].
      * right. destruct (Z.leb_spec x p); [| lia]. destruct (Z.ltb_spec acc x); cbn; lia.
      * left. exact HIn.
      * right. destruct (Z.leb_spec x p); cbn; [| reflexivity].
        assert (x <= acc) by (apply HX; [left; reflexivity| lia]). destruct (Z.ltb_spec acc x); [lia| reflexivity].
    + destruct (Z.leb_spec x p); cbn; [| exact HA]. destruct (Z.ltb_spec acc x); [| exact HA].
      apply HX; [left; reflexivity| lia].
    + exact HP.
    + intros x' Hx' Hp. apply HX; [right; exact Hx'| exact Hp].
Qed.

Lemma firstn_S_nth : forall {T} (l : list T) k d, (k < length l)%nat -> firstn (S k) l = firstn k l ++ [nth k l d].
Proof.
  intros T l. induction l as [|y l IH]; intros [|k] d H; cbn in H |- *; try lia; [reflexivity|].
  rewrite (IH k d) by lia. reflexivity.
Qed.

Section CANSEC1. Context {rc : runConstT}.

Local Ltac norm_addr H := match type of H with rw_cells _ _ ?a _ => let v := eval vm_compute in a in change a with v in H end.

(** ASecFrame.asec_chunk_frame with the chunk's and its shadow's separation from W given (W may write the allocator's
    spin lock, which sec_untouched excludes) *)
Lemma asec_chunk_frame' : forall L W m m' mb ms n idx lv,
  munch W m m' -> wmono asegs m m' -> sec_wf1 L (CSec mb ms n) ->
  disjoint_from W mb ms -> disjoint_from W (shad mb) (ms / 8) ->
  asec_chunk m (CSec mb ms n) idx lv -> asec_chunk m' (CSec mb ms n) idx lv.
Proof.
  intros L W m m' mb ms n idx lv MU WM WF1 DC DS CH. pose proof WF1 as WF0. cbn [sec_wf1] in WF0.
  destruct WF0 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
  pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & RSE & RSR & _ & NSE & _ & MSR & MSM & _). rewrite <- G4 in MSR, MSM.
  assert (GR : 0 <= granules n /\ shad (mb + SEC_UOFF) = shad mb + 768 /\ 768 + granules n <= ms / 8).
  { unfold granules, SEC_UOFF. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div. clear -G1 G5 RSR NSE MSR MSM. Z.div_mod_to_equations. lia. }
  destruct GR as (GR1 & GR2 & GR3).
  cbn [asec_chunk] in CH |- *. destruct CH as (H1 & H2 & H3 & H4 & (b1 & ctx & H5 & B1 & B3 & CX) & H6 & S1 & S2 & S3).
  unfold SEC_UOFF in *.
  split; [eapply cells_frame; [exact H1| exact MU| exact WM| cbn; eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply junk_frame; [exact H2| exact MU| exact WM| intros _; eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply cells_frame; [exact H3| exact MU| exact WM| cbn; eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply junk_frame; [exact H4| exact MU| exact WM| intros _; eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split. { exists b1, ctx. split; [| split; [exact B1| split; [exact B3| exact CX]]].
           eapply cells_frame; [exact H5| exact MU| exact WM| cbn; eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G4 G5; lia]. }
  split; [eapply junk_frame; [exact H6| exact MU| exact WM| intros _; eapply disjoint_from_sub; [exact DC| | |]; clear -RSR NSE MSR G4 G5; lia]|].
  split; [eapply fill_frame; [exact S1| exact MU| exact WM| intros _; eapply disjoint_from_sub; [exact DS| | |]; clear -GR3 GR1; lia]|].
  assert (GRP : 0 < granules n) by (unfold granules; rewrite shlen_div; clear -G5; Z.div_mod_to_equations; lia).
  split; [eapply cells_frame; [exact S2| exact MU| exact WM| cbn; rewrite Nat.add_0_r, Z2Nat.id by exact GR1; rewrite GR2; eapply disjoint_from_sub; [exact DS| | |]; clear -GR3 GR1 GRP; lia]|].
  eapply fill_frame; [exact S3| exact MU| exact WM| intros POS; rewrite GR2; eapply disjoint_from_sub; [exact DS| | |]; clear -GR3 GR1 POS; lia].
Qed.

(** a quarantined secondary chunk as W8 takes it: the header, the rest junk, the shadow writable *)
Lemma asec_chunk_to_rc : forall L m mb ms n idx,
  sec_wf1 L (CSec mb ms n) -> asec_chunk m (CSec mb ms n) idx false -> ARecycleS.asec_chunk_rc m (CSec mb ms n) idx.
Proof.
  intros L m mb ms n idx WF1 CH. pose proof WF1 as WF0. cbn [sec_wf1] in WF0.
  destruct WF0 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
  pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & RSE & RSR & _ & NSE & _ & MSR & MSM & _). rewrite <- G4 in MSR, MSM.
  assert (GR : 0 <= granules n /\ shad (mb + SEC_UOFF) = shad mb + 768 /\ 768 + granules n <= ms / 8).
  { unfold granules, SEC_UOFF. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div. clear -G1 G5 RSR NSE MSR MSM. Z.div_mod_to_equations. lia. }
  destruct GR as (GR1 & GR2 & GR3).
  cbn [asec_chunk ARecycleS.asec_chunk_rc] in CH |- *.
  destruct CH as (H1 & H2 & H3 & H4 & (b1 & ctx & H5 & B1 & B3 & CX) & H6 & S1 & S2 & S3).
  unfold SEC_UOFF in *.
  split; [exact H1| split].
  - pose proof (junk_of_cells _ _ _ H3) as J3. change (Z.of_nat (cells_size _)) with 16 in J3.
    pose proof (junk_of_cells _ _ _ H5) as J5. change (Z.of_nat (cells_size _)) with 16 in J5.
    assert (JA : junk_at m (mb + 32) (4096 - 32 + 16)).
    { apply junk_merge; [exact H2| replace (mb + 32 + (4096 - 32)) with (mb + 4096) by lia; exact J3| lia| lia]. }
    assert (JB : junk_at m (mb + 32) (4096 - 32 + 16 + (2048 - 32))).
    { apply junk_merge; [exact JA| replace (mb + 32 + (4096 - 32 + 16)) with (mb + 4096 + 16) by lia; exact H4| lia| lia]. }
    assert (JC : junk_at m (mb + 32) (4096 - 32 + 16 + (2048 - 32) + 16)).
    { apply junk_merge; [exact JB| replace (mb + 32 + (4096 - 32 + 16 + (2048 - 32))) with (mb + 6144 - 16) by lia; exact J5
      | lia| lia]. }
    assert (JD : junk_at m (mb + 32) (4096 - 32 + 16 + (2048 - 32) + 16 + (ms - 6144))).
    { apply junk_merge; [exact JC| replace (mb + 32 + (4096 - 32 + 16 + (2048 - 32) + 16)) with (mb + 6144) by lia; exact H6
      | lia| lia]. }
    replace (ms - 32) with (4096 - 32 + 16 + (2048 - 32) + 16 + (ms - 6144)) by lia. exact JD.
  - pose proof (fill_is_junk _ _ _ _ S1) as K1. pose proof (fill_is_junk _ _ _ _ S3) as K3.
    assert (K2 : junk_at m (shad mb + 768) (granules n)) by (rewrite <- GR2; exists (sec_user_shadow false n); exact S2).
    assert (KA : junk_at m (shad mb) (768 + granules n)) by (apply junk_merge; [exact K1| exact K2| lia| lia]).
    assert (KB : junk_at m (shad mb) (768 + granules n + (ms / 8 - 768 - granules n))).
    { apply junk_merge; [exact KA| replace (shad mb + (768 + granules n)) with (shad (mb + 6144) + granules n)
        by lia; exact K3| lia| lia]. }
    replace (768 + granules n + (ms / 8 - 768 - granules n)) with (ms / 8) in KB by lia.
    rewrite shlen_div. destruct KB as [bs [_ WR]]. cbn [cells_size csize] in WR. rewrite Nat.add_0_r, Z2Nat.id in WR by lia.
    exact WR.
Qed.

(** a secondary chunk's map_beg is the search's answer for any p inside its mapping *)
Lemma sec_nearest : forall L order cs i mb ms n p,
  nth_error order i = Some (CSec mb ms n) -> Permutation order cs -> Forall (sec_wf1 L) cs -> sec_disjoint cs ->
  mb <= p < mb + ms -> nle p 0 (map sec_mb order) = mb.
Proof.
  intros L order cs i mb ms n p NTH PERM WF DIS RP.
  assert (INC : forall c0, In c0 order -> In c0 cs) by (intros c0 H; eapply Permutation_in; [exact PERM| exact H]).
  assert (INch : In (CSec mb ms n) cs) by (apply INC; eapply nth_error_In; exact NTH).
  assert (WF1 : forall c0, In c0 cs -> sec_wf1 L c0) by (intros c0 H; rewrite Forall_forall in WF; apply WF; exact H).
  pose proof (WF1 _ INch) as (M0 & AB & _). unfold ablk, AIMG_HI, KLS in AB.
  apply nle_max.
  - left. change mb with (sec_mb (CSec mb ms n)). apply in_map. eapply nth_error_In. exact NTH.
  - lia.
  - lia.
  - intros x Hx Hp. apply in_map_iff in Hx as (cj & <- & Hj).
    destruct (Z.eq_dec (sec_mb cj) mb) as [E| NE]; [lia|].
    assert (NEQ : cj <> CSec mb ms n) by (intros ->; cbn in NE; lia).
    destruct DIS as [_ DIS]. destruct (DIS cj (CSec mb ms n) (INC _ Hj) INch NEQ) as [D1 | D1];
      cbn [sec_mb sec_ms] in D1 |- *; [| lia].
    pose proof (WF1 _ (INC _ Hj)) as WFj. destruct cj as [c0 n0| mbj msj nj]; [contradiction|].
    destruct WFj as (_ & _ & _ & -> & NB & _). unfold AREQMAX in NB.
    pose proof (sec_map_size_bounds nj ltac:(lia)). cbn [sec_mb sec_ms] in D1 |- *. lia.
Qed.

(* F_adealloc's stats-word load *)
Local Ltac aload ST8 i AEXPR :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let RD := fresh "RD" in
    pose proof (u64arr_read asegs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length; lia) ltac:(lia) ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.
Local Ltac astore ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok asegs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write asegs mm A ws i v ST8 ltac:(rewrite ?upd_length; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.
Local Ltac trc M WMx H solver :=
  let mc := lazymatch type of M with munch _ _ ?x => x end in
  let A := lazymatch type of H with rw_cells _ _ ?a _ => a end in
  let cs := lazymatch type of H with rw_cells _ _ _ ?c => c end in
  let H' := fresh H in
  assert (H' : rw_cells asegs mc A cs) by (eapply cells_frame; [exact H| exact M| exact WMx| solver]);
  clear H; rename H' into H.

(** the search loop, [a1115] .. [a1115], from entry j to the end (memory untouched) *)
Lemma lgbb_loop : forall RNG (Q : machine_state -> Prop) (d : nat) (B p nr j n : Z) (ws : list word) (m0 : amem)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc,
  d = Z.to_nat (n - j) -> 0 <= j < n -> Z.of_nat (length ws) = n ->
  0 <= B -> B + 8 * n < 2^64 -> 0 <= p < 2^64 ->
  nr = nle p 0 (map bv_unsigned (firstn (Z.to_nat j) ws)) -> 0 <= nr <= p ->
  u64arr asegs m0 B ws -> mem_inv asegs m0 -> rng RNG B (8 * n) ->
  (forall (t0' a5' a6' a7' : word),
     evtF asegs RNG Q
       (MS (mkR ra sp gp tp t0' t1 t2 s0 s1 a0 (Z_to_bv 64 p) (Z_to_bv 64 (B + 8 * n))
                (Z_to_bv 64 (nle p 0 (map bv_unsigned ws))) (Z_to_bv 64 (B + 8 * n)) a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrAU.f__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv + 0x98)) fc None m0 (seg_rom asegs))) ->
  evtF asegs RNG Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 p) (Z_to_bv 64 (B + 8 * j)) (Z_to_bv 64 nr)
             (Z_to_bv 64 (B + 8 * n)) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrAU.f__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv + 0x6c)) fc None m0 (seg_rom asegs)).
Proof.
  intros RNG Q d. induction d as [|d IH]; intros until fc; intros HD HJ HN B0 B1 P0 HNR NRB UA MI RA K; [lia|].
  aload UA j (B + 8 * j).                      (* ld a5,0(a2): the next entry *)
  set (wx := nth (Z.to_nat j) ws (Z_to_bv 64 0)) in *.
  word_range wx XR.
  setreg 15 (Z_to_bv 64 (bv_unsigned wx)) ltac:(apply Z_to_bv_bv_unsigned).
  assert (NRX : nle p 0 (map bv_unsigned (firstn (Z.to_nat (j + 1)) ws))
                = if (bv_unsigned wx <=? p) && (nr <? bv_unsigned wx) then bv_unsigned wx else nr).
  { replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia. rewrite (firstn_S_nth _ _ (Z_to_bv 64 0)) by lia.
    rewrite map_app. cbn [map]. rewrite nle_app1. rewrite <- HNR. reflexivity. }
  (* the loop's step: a2 += 8, then out or around *)
  assert (NRB' : 0 <= nle p 0 (map bv_unsigned (firstn (Z.to_nat (j + 1)) ws)) <= p).
  { rewrite NRX. destruct ((bv_unsigned wx <=? p) && (nr <? bv_unsigned wx)) eqn:EB; [| lia].
    apply andb_prop in EB as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia. }
  match goal with |- evtF ?segs ?RN ?QQ (MS ?R ?FF _ ?fcc ?rv ?mm ?ro) =>
    assert (K5C : forall (t0' a5' a6' a7' : word),
      evtF segs RN QQ
        (MS (mkR ra sp gp tp t0' t1 t2 s0 s1 a0 (Z_to_bv 64 p) (Z_to_bv 64 (B + 8 * j))
                 (Z_to_bv 64 (nle p 0 (map bv_unsigned (firstn (Z.to_nat (j + 1)) ws)))) (Z_to_bv 64 (B + 8 * n))
                 a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FF (Z_to_bv 64 (AddrAU.f__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv + 0x64)) fcc rv mm ro))
  end.
  { intros t0' a5' a6' a7'. cbv delta [mkR].
    step.                                      (* add a2,a2,8 *)
    step. if_cases K2; zify_cond K2.           (* beq a2,a4 *)
    - (* the last entry: out *)
      assert (JN : j + 1 = n) by lia.
      rewrite <- JN in K. rewrite <- JN.
      replace (Z.to_nat (j + 1)) with (length ws) by lia. rewrite firstn_all.
      setreg 12 (Z_to_bv 64 (B + 8 * (j + 1))) ltac:(f_equal; lia). eapply K.
    - (* around *)
      setreg 12 (Z_to_bv 64 (B + 8 * (j + 1))) ltac:(f_equal; lia).
      eapply (IH B p _ (j + 1) n ws m0); [lia| lia| exact HN| exact B0| exact B1| exact P0| reflexivity| exact NRB'
        | exact UA| exact MI| exact RA| exact K]. }
  remember (bv_unsigned wx) as x eqn:Ex in *.
  destruct (Z.leb_spec x p) as [XP | XP].
  - (* the entry is at or below p *)
    step. setreg 17 (Z_to_bv 64 (p - x)) ltac:(rewrite !unsigned_lit by lia; reflexivity).   (* sub a7,a1,a5 *)
    step. setreg 5 (Z_to_bv 64 (p - nr)) ltac:(rewrite !unsigned_lit by lia; reflexivity).   (* sub t0,a1,a3 *)
    step.                                                                                      (* mv a6,a5 *)
    step. if_cases K0; zify_cond K0.                                                          (* bltu a7,t0 *)
    + (* nearer: take it *)
      step. if_cases K1; zify_cond K1; [exfalso; lia|].                                       (* bltu a1,a5 *)
      step. step.                                                                              (* mv a3,a6; j *)
      setreg 13 (Z_to_bv 64 (nle p 0 (map bv_unsigned (firstn (Z.to_nat (j + 1)) ws)))) ltac:(rewrite NRX;
        rewrite (proj2 (Z.ltb_lt nr x) ltac:(lia)); reflexivity). eapply K5C.
    + step. step. if_cases K1; zify_cond K1; [exfalso; lia|].                                 (* mv a6,a3; bltu *)
      step. step. step.                                                                        (* j; mv a3,a6; j *)
      setreg 13 (Z_to_bv 64 (nle p 0 (map bv_unsigned (firstn (Z.to_nat (j + 1)) ws)))) ltac:(rewrite NRX;
        rewrite (proj2 (Z.ltb_ge nr x) ltac:(lia)); reflexivity). eapply K5C.
  - (* the entry is above p: skipped either way *)
    step. step. step. step. if_cases K0.
    + step. if_cases K1; zify_cond K1; [| exfalso; lia]. 
      setreg 13 (Z_to_bv 64 (nle p 0 (map bv_unsigned (firstn (Z.to_nat (j + 1)) ws)))) ltac:(rewrite NRX;
        reflexivity). eapply K5C.
    + step. step. if_cases K1; zify_cond K1; [| exfalso; lia]. 
      setreg 13 (Z_to_bv 64 (nle p 0 (map bv_unsigned (firstn (Z.to_nat (j + 1)) ws)))) ltac:(rewrite NRX;
        reflexivity). eapply K5C.
Qed.

(** LargeMmapAllocator::GetBlockBegin(p) ([a1115]), p inside the secondary chunk at mb (the array's search answer):
    the spin lock taken and dropped, the search, the header checks; returns mb + page size *)
Lemma lgbb_spec : forall RNG (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : amem) (lo p B n nres mb ms nd idx : Z) (ws : list word),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 -> mem_inv asegs m ->
  rw_cells asegs m (AINSTANCE + 64) [C8 (Z_to_bv 64 4096)] ->
  rw_cells asegs m (AINSTANCE + 72) [C8 (Z_to_bv 64 B)] ->
  rw_cells asegs m (AINSTANCE + 112) [C8 (Z_to_bv 64 nres); C8 (Z_to_bv 64 n)] ->
  rw_cells asegs m (AINSTANCE + 680) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0)] ->
  u64arr asegs m B ws -> Z.of_nat (length ws) = n -> 0 < n -> AIMG_HI <= B -> B + 8 * n <= ATOP ->
  rw_cells asegs m mb [C8 (Z_to_bv 64 mb); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 nd); C8 (Z_to_bv 64 idx)] -> 32 <= ms ->
  nle p 0 (map bv_unsigned ws) = mb -> mb mod 4096 = 0 -> AIMG_HI <= mb -> mb <= p < mb + ms -> mb + ms <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG B (8 * n) -> rng RNG mb 32 ->
  (forall (m' : amem) (a1' a2' a3' a4' a5' a6' a7' t0' : word),
     munch [(bv_unsigned sp - 32, bv_unsigned sp); (AINSTANCE + 680, AINSTANCE + 684)] m m' ->
     wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
     rw_cells asegs m' (AINSTANCE + 680) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0)] ->
     Q (MS (mkR ra sp gp tp t0' t1 t2 s0 s1 (Z_to_bv 64 (mb + 4096)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  evtF asegs RNG Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (AINSTANCE + 64)) (Z_to_bv 64 p) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrAU.f__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv) fc None m (seg_rom asegs)).
Proof.
  intros until ws. intros ST CEIL LO MI PGc Bc Nc LK UA LW NP B0 B1 HD MS32 NLE M4 MB0 PR MS1 RIMG RSTK RB RH KONT.
  pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (AINSTANCE + 680, AINSTANCE + 684)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  unfold AINSTANCE, AIMG_HI in *. norm_addr PGc. norm_addr Bc. norm_addr Nc. norm_addr LK.
  word_range sp SPR.
  carve_frame 32%nat ST.
  do 5 step.                                   (* add sp,-32; sd ra / s0 / s1 / s2 *)
  step. step. step. step.                      (* add s0,a0,616; li a2,255; and a3,s0,-4; li a4,1 *)
  (* the spin lock: byte 0 of the word 0 -> 1 *)
  apply (rw_hdr_to_C4 _ _ 0 0 _ ltac:(lia) ltac:(lia)) in LK.
  let a := getreg 13 in assert (AMOL : amo_aligned AW a = true) by (apply amo_alignedW_intro; lia).
  amo_stepA AMOL.                              (* lr.w.aq a5,(a3) *)
  rewrite ?sx32_lit by lia.
  zstep. zstep. zstep. zstep.                  (* mv a6,a4; xor; and; xor *)
  amo_stepA AMOL.                              (* sc.w a6,a6,(a3) *)
  step. if_lit.                                (* bnez a6 *)
  change (Z_to_bv 64 1) with (Z_to_bv 64 (1 + 256 * 0)) in LK.
  apply (rw_C4_to_hdr _ _ 1 0 _ ltac:(lia) ltac:(lia)) in LK.
  zstep.                                       (* zext.b a2,a5 *)
  step. if_lit.                                (* bnez a2: the lock was free *)
  step.                                        (* ld a4,56(a0): n *)
  step. if_cases K0; zify_cond K0. { exfalso. lia. }        (* beqz a4 *)
  step. step.                                  (* li a3,0; ld a2,8(a0): the array *)
  step.                                        (* sll a4,a4,3 *)
  setreg 14 (Z_to_bv 64 (8 * n)) ltac:(rewrite unsigned_lit by lia; rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia).
  step.                                        (* add a4,a2,a4 *)
  step.                                        (*         *)
  setreg 12 (Z_to_bv 64 (B + 8 * 0)) ltac:(f_equal; lia).
  eapply (lgbb_loop RNG _ (Z.to_nat (n - 0)) B p 0 0 n ws); [reflexivity| lia| exact LW| lia| lia| lia
    | reflexivity| lia| exact UA| exact MI| exact RB| ].
  intros t0' a5' a6' a7'. rewrite NLE.
  step. if_cases K1; zify_cond K1. { exfalso. lia. }        (* beqz a3 *)
  step.                                        (* ld a4,0(a3): map_beg *)
  step. if_cases K2; zify_cond K2. { exfalso. lia. }        (* bltu a3,a4 *)
  step. step.                                  (* ld a2,8(a3): map_size; add a4,a2,a4 *)
  step. if_cases K3; zify_cond K3. { exfalso. lia. }        (* bgeu a3,a4 *)
  step. if_cases K4; zify_cond K4. { exfalso. lia. }        (* bltu a1,a3 *)
  step. if_cases K5; zify_cond K5. { exfalso. lia. }        (* bgeu a1,a4 *)
  step. step. step.                            (* ld a0,0(a0); add a1,a0,-1; and a1,a1,a3 *)
  setreg 11 (Z_to_bv 64 0) ltac:(rewrite unsigned_lit by lia; f_equal; change 4095 with (Z.ones 12);
    rewrite Z.land_comm, Z.land_ones by lia; change (2^12) with 4096; lia).
  step. if_lit.                                (* bnez a1: page aligned *)
  step. step.                                  (* add a0,a0,a3;         *)
  step. step.                                  (* fence rw,w; sb zero,0(s0): the lock dropped *)
  do 4 step. step. step.                       (* the reloads; add sp,32; ret *)
  release_frame FR ST (bv_unsigned sp).
  setreg 10 (Z_to_bv 64 (mb + 4096)) ltac:(rewrite ?unsigned_lit by lia; f_equal; lia).
  apply evtF_done. eapply KONT; eassumption.
Qed.

(** the spin mutex's word: ainstance's byte at AINSTANCE + 680 and asec_inst's three bytes after it, as GetBlockBegin
    reads it (two bytes, then a halfword) *)
Lemma lock_cells : forall m,
  rw_cells asegs m (AINSTANCE + 680) [C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (AddrAU.d__ZN6__asanL8instanceE + 0x2a9) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (AINSTANCE + 680) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0)].
Proof.
  intros m A B.
  assert (C : rw_cells asegs m (AINSTANCE + 680)
                ([C1 (Z_to_bv 8 0)] ++ [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]))
    by (apply rw_cells_app; split; [exact A| exact B]).
  eapply rw_cells_recast; [exact C| cbn; tauto| vm_compute; reflexivity| reflexivity].
Qed.

Lemma lock_cells_inv : forall m,
  rw_cells asegs m (AINSTANCE + 680) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0)] ->
  rw_cells asegs m (AINSTANCE + 680) [C1 (Z_to_bv 8 0)]
  /\ rw_cells asegs m (AddrAU.d__ZN6__asanL8instanceE + 0x2a9) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].
Proof.
  intros m H.
  assert (C : rw_cells asegs m (AINSTANCE + 680)
                ([C1 (Z_to_bv 8 0)] ++ [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]))
    by (eapply rw_cells_recast; [exact H| cbn; tauto| vm_compute; reflexivity| reflexivity]).
  apply rw_cells_app in C. destruct C as [CA CB]. split; [exact CA| exact CB].
Qed.

(** F_aensure.m3_cells_frame for a W that may write the spin lock's word (inside the image): every image cell of
    m3_cells is apart from [a1115] .. [a1115] *)
Lemma m3_cells_frame2 : forall L m m' W, F_aensure.m3_cells L m -> munch W m m' -> wmono asegs m m' ->
  (forall A k, 0 <= k -> AddrAU.img_lo <= A -> A + k <= AddrAU.img_hi -> (A + k <= (AddrAU.d__ZN6__asanL8instanceE + 0x2a8) \/ (AddrAU.d__ZN6__asanL8instanceE + 0x2ac) <= A) -> disjoint_from W A k) ->
  disjoint_from W (al_ctx L + 152) 8 -> F_aensure.m3_cells L m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_aqcrs ()) [] "#&Bup%1p%2p%3p%4p'2g0000g001MS10g0020S11g002NS12Q!s%1g0033S13O1O1S14O1S15O1S16!s7%7O1S18O1g003XQ10Q11Q!sG%9O1O1pB1000S1:Q1:g004:S1;g004Z!sX$5aS1<f3f2O2g007AS1=g007\S1>f3O1Q!s5$9@S1?!s5,:`S1@g00;kS1Af3g00=CS1B!u+5=aS1C!s4$C!s%'!sF+!s>/!s/%!uV&DO1S1E!s2%FO1S1GO1S1HO1!s$,S1I!s/'J!s:,Kg00>FS1Lg00>fS1Mg00@0S1Ng00A:S1OQ19Q1B!t7%2!ut$A`S1PQ1MO1O3S1QO4Q1=Q1@Q1Af3Q!uH,CQ!t6/RQ1LQ!t+$B@S1SQ1OQ18g00CJS1TO2S1UO1Q!s}-V!s}0g00ChS1W!sk+EAS1X!sk+FKS1YO2!sh1Z!tg2Y!sc%Q!s^-GcS1[f4!uP%!sb,!tI3I=S1\Q!sP%Q!wy0!wP%4!w,1]O2!t95IZS1^!t9B!t&7!xr2!y/5EO1S1_!tP1`!s/'a!s>/O1S1b!th5K2S1c!thP!s%2CQ!t?'O1S1dO1S1e!tB/f!tB'!xd&!ss$C!s%~!{{%!s$=S1g!sGAO1S1h!v/3S1i!wtA!uk0j!w/2Q1\Q!w,%g00LRS1kO2!w75!w4:CQ1d!tl1l!t,'NQ!}Y&T!t|3mO4!t1$!s$0g00MfS1nf2f4f3O3g00NoS1oQ1Af5f4!s7$P8S1pQ1pg00PVS1qQ1Tf0O2S1rQ1q!xx@!s%%7!ty1s!s3/tf2O2S1u!sp$\!#6A$!syF!s%%!xK%!#5o4DO1S1vO1S1w!t8,x!tT/!s$5S1yO2S1zg00Q2S1{!t_&4f3O2!wr$B!tG7!|^4|!sO4!s+2!#7F%}!sY,~!s1+20O2S21O2!tK%Q!st0CQ!sP/2O2S23f!x@$S24g00QLS25f:!w|%!#:M$!s+5i201kpB1120i211A!s1$1Q25f5!t?$[f8O1Q1]O2S26!tK$5O1S27O3Q1<f9f7O2!t%;f0Q1>f5O1!{y$?f6!s0&!{%$6Q1KQ!#8i06Q1RQ!#7}06Q1WQ!#7N06!#7N4Q1[f7!#4L>6!uA&7!uA&!sf4^!sfD!#5m2Q1c!sZDfQ!~o16Q!~S;!tg$!~N=6Q1lQ!}e9!vz&7!vz/7!vz57!vz57!vz57!vz98!u^?7Q26!vn6!sZB!vn8!sZC!vn37!vn<8!vnA7!vn;Q1nf6f8f!{E$oQ1Af9f8O3Q1p!s%$rQ1uQ1zQ24Q25f>!|hA!|c%!|^,9!zC&<!|^+8Q!|V'=f;!|VA?f9!xP/:!xP5:!xP5:!xP5:!xP9;!w@?:!u/&;!|L=!sfC!x\7!sZC!x\3:!x\<;!x\A:!x\=!t&';!vn5;!vn5;!vn5;!vn9<!uR?;Q28!vb6!sZB!vb8!sZC!vb3;!vb<<!vbA;!vb9Q1nf:f<f;!|>+=f<!|>;B!|>Q=!z5&@!|>+9!|>+Af?!|>A!u'$=!xD5>!xD5>!xD5>!xD9?!w4?>!t}&?!|4=!sfC!xP7!sZC!xP3>!xP<?!xPA>!xP;!t$'?!vY5?!vY5?!vY9@!u=??Q29!vM6!sZB!vM8!sZC!vM3?!vM<@!vMA?!vM7Q1nf>f@f?!{u+Af@!{u;F!{uQA!yv&D!{u+:!{u+EfC!{uFA!x/5B!x/5B!x/9C!vw?B!tj&C!{b=!sfC!x;7!sZC!x;3B!x;<C!x;AB!x;9!s~'C!vD5C!vD9D!u$?CQ2:!v86!sZB!v88!sZC!v83C!v8<D!v8AC!v85Q1nfBfDfC!{K+EfD!{K;J!{KQE!y_&H!{K+;!{K+IfG!{KFE!wr5F!wr9G!vb?F!tW&G!{8=!sfC!w~7!sZC!w~3F!w~<G!w~AF!w~7!s|'G!v/9H!tk?GQ2;!u{6!sZB!u{8!sZC!u{3G!u{<H!u{AG!u{3Q1nfFfHfG!zy+IfH!zy;N!zyQI!yH&L!zy+<!zy+MfK!zyFI!w]9J!vM?J!tD&K!zf=K!sfB!wi7!sZC!wi3J!wi<K!wiAJ!wi5!sz'KQ2<!uE6L!ti?K!uE9!sZC!uE3K!uE<L!uEAK!uE1Q1nfJfLfK!z-+MfL!z-;R!z-QM!xh&P!xh'!z''QfO!z'F!se'N!yO=N!vT?N!w09O!sZB!w03N!w0<O!w0AN!w03!sx'O!tg9P!tg?O!tg5O!tg<P!tgAO!tg/Q1nfNfPfO!xo+QfP!xo;V!xoQQ!x0&T!xo3UfS!xoFQ!vF9R!vF?R!vF5R!vF<S!vFAR!vF1!sv'S!t15S!t1<T!t1AS!t1,Q1nfRfTfS!wO+UfT!wO;Z!wOQU!wO&X!wO3YfW!wOFU!uh5V!uh<W!uhAV!uh/!st'W!st<X!stAW!st'Q1nfVfXfW!v\+YfX!v\;^!v\QY!v\&\!v\3]f[!v\FY!uS<Z!uSAZ!uS/Yf[fZ!uS+\f[!uS;a!uSQ\!uS&_!uS1!w`'_!#v4B!s;5_!#l\$=!#lg+>!s/'?O!#n902@!v74!#nH7!#y1-!$#11!sJ+!#n\%S2A!t11BO1S2C!tG1!s$$!w;$!tLA!tI>2Q1F!s{6!t/gCQ!$%'0!s$1S2D!t$G!wd8!t1%G!sy5EO1S2!uF/!t0C!ss$2E!sn0!sZE!t1/S2G!{^2!s$+S2H!#3r-_!#yB6CQ!yd5I!u%C!w+2!s%-!zm,!ss'J!s71!tz1S2K!tp>!t2'!sj3S2L!y#I!x-5!y</v!sx/M!tu2!s$,!wU@C!t<:CQ!sxC!wu,S2N!u{12D!wGF!s%A!$$cC!wN3O!tQ2G!tQ7C!s%Oh!tOAS2P!v{4UO1S2Q!s7&2Q!tn/R!vH%S!yE;!wI/I!t83T!#gB%!#71<!se'!#58&S2U!si1V!v-d!t-%P!tj1!s$:!wc2W!#U40<faf_O2fY!uH&aQ2@Q!~J1bQ2IQ!|k1bQ2LQ!z%1bQ2DQ!xi1bQ2GQ!w,1bQ!v_1bQ2VQ!tb3!sS'c!tG5c!tG5c!tG5c!tG5c!tG2c!tG3Q1<fefcO2!#>c'e!tM5f!tM5f!tM5f!tM5f!tM2f!tM5!sQ'g!t25g!t25g!t25g!t22g!t21Q1<fifg!uW-i!t85j!t85j!t85j!t82j!t83!sO'k!su5k!su5k!su2k!su/Q1<fmfk!u,-m!s{5n!s{5n!s{2n!s{1!sM'o!s`5o!s`2o!s`,Q1<fqfo!t[-q!sf5r!sf2r!sf/!sK's!sK2s!sK'Q1<fufs!t1-u!sQ2v!sQ,!st'w!#<}8!s%&2Q!#Cu&!s$1S2X!#=4K!sp'1!#;<-2Q!#C`0!t39!$A822!#e>/wQ2Y!tT7s!#4i4[!s^2!#4W2w!#7j3!s/12B!to9\!#IH%!vi7!#6h$!#7g1]Q2R!|e/yfwO2fm!sh&yQ2XQ!u[1zQ2YQ!u61z!u65zQ!tY1zQ!t82!sO'{!su5{!su5{!su2{!su/Q1<f}f{!y}-}!s{5~!s{5~!s{2~!s{1!sM&p+01@!sc4!s<&!sf/!s9&!si'Q1<p+01B!s=$!tj,!s:$!su8C!su5C!su/!sQ-D!sQ5D!sQ'!tF&F!s;$!tF1F!s]5G!s]'S2^g00R]S2_Q1>!sA$O!$9n%!s3/!s^,!$#@%S2`!s?3!#vb$S2a!s?3!#nV1!s<&!#fq5p+01I!|C5b!sc5\!sT,!#hC%c!su4^!su:dO4S2e!sx3!#[Z5!sf:fO4S2g!sf3!#Wq$S2h!s?3!#TT8!u3+!#TW3S2!sn$j!sk0!#T`$S2kO2S2lO2S2mO2S2nO2S2o!#<o&S2pO2Q2_!xU0!z0%S2q!tf2!#>W%S2r!s?3!#<?$S2s!s?3!#:Q$S2t!s?3!#95$S2u!s?3!#8C$S2v!s<0!#8I$S2wO2S2xO2S2yO2S2zO2S2{O2g00S8S2|!sW&!{8$H!uD-f5f[fZfYQ2@g00TNS2}g00TnS2~Q!s%~!s%Tg00UMS30!#6s'3!#6~+32O!#7j23!$Mq3S34!s93!s$EQ1Pg00UlS35O1Q1;Q35O1g00VXS36Q1p!s3$W6S37!s3+TS38g00X8S39!s;'XcS3:g00YBS3;Q3;g00YbS3<g00ZBS3=!$L3$ZmS3>Q1pQ1TO2S3?g00[PS3@Q!s<&!#9}$wO1S3AO1S3BO2S3CO4g00\7S3DO7g00\WQ!tF&Q3<O2S3Eg00]9f0f2g00]kg00^ES3Fg00^eS3G!y8$_EQ!s8$__f0f2O2Q3GO3dg00`K!t^%f1O3O4S3Hi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q1qQ1TQ3BO2f0i257__arith!sD$5Q1PQ!vw/Q!vr&Q!vm&Q38!uC,:Q!vY$Q3<Q!vO$!v4'tO2S3IQ!vE+2@O2S3JO4Q3DO7Q3EQ3H!t|%!tp%!tg-t!sS$f0!t\fg00`jS3!vM$3JQ3CO3S3L!td,1yO2S3M!tdG\Q2@!vP$S3N!s^$!toKg00aMS3O!tt9!vi@!tx%K!vu-|O2S3P!vr'0O2O3S3Q!u6+!st@!sn%!sc+2!sc%R!t2$!w_'!u{?{Q1qQ3NQ!$Q%&23!wo$!v$,O6Q25p!#<{$@Q2}g00b1S3SQ2!#_{$3eO:S3TQ2_Q2rQ2{Q!#5V8IQ2KfQ!#5V&IQ2}Q32O1S3U!zXb?!zM-7O2S3V!xgGT!sS$!uZ'S3W!tTb!{{/IO2S3X!{{JI!{{j!xx'XQ3VO3S3Y!t_$!{kKI!vZ&Z!{kPQ!{fX!th%!{EJ!{/%X!{/LZ!{/0I!{/;!z>%SQ2K!{&+!{#$sQ2z!{#:LQ2NfM!{#'L!sg$3!#A5$!z|i1BQ16O1S3[O2S3\!{+I3[!yVl!{%/LO2S3]!{%JL!{%r]Q3\O3S3^!{%PL!v&$S3_!{%~!{%'^!{%U]!{%L_!{%0L!{%;L!{%'N!{%1tQ2y!{%:DQ2OfI!{%'DQ3UQ!#5OoDO2S3`!yLJD!yLr`!#5O%a!yLPD!#5O%b!yL~!yL'a!yLU`!yLLb!yL0D!yL;D!yL'O!yL1uQ2x!yL:GQ2SfE!yL'G!sg$4!#5OrwO1S3cO2S3d!#5OIc!#5OwGO2S3e!{%JG!{%reQ3dO3S3f!{%PG!v&$S3g!{%~!{%'f!{%Ue!{%Lg!{%0G!{%;G!{%'S!{%1vQ2w!{%:TQ1QfA!{%'TQ2}Q2~Q!#R?$S3h!{1q3O1O2S3i!{-I!sX+!#Eb+j!{6nTO2S3k!{6JT!{6rkQ3iO3S3l!{6P!v2-S3m!{;~!{;'l!{;Uk!{;Lm!{;0T!{;;T!{;&1Q!zR%n!{>&!{58VQ2Wf@!{5'V!#=^sVO2S3o!yKJV!yKro!#=^%p!yKPV!#=^%q!yF~!yF'p!yFUo!yFLq!yF0V!yF;V!#5[&W!#5['O4!s$,!#j0+eQ2_!#j1,2p!#e=2!#p=1!s<&!#nL$S3rQ1=Q!#eY4!#k\$S3sQ2^O2S3tO2S3uO2!zo:XQ2Zf=!zo'X!zotXO2S3v!zoJX!zorv!zo&w!zoPX!zo&x!zo~!zo'w!zoUv!zoLx!zo0X!zo;X!zo'Z!#=L/3rQ3u!yL:YQ2[f9!yL'Y!yLtYO2S3y!yLJY!yLry!yL&z!yLPY!yL&{!yL~!yL'z!yLUy!yLL{!yL0Y!yL;Y!yL'[!#Cr0qQ3tQ!#bS$3sQ2^!yX:\Q1mf1!yX'\Q3hQ!#B<o\O2S3|!yXJ\!yXr|!#B<%}!yXP\!#B<-~!y]~!y]'}!y]U|!y]L~!y]0\!y];\!#B<&mO1O1S40!#B<>]Q2Rf0!yK']!#3}s]O2S41!yKJ]!yKq41!#3}$42!yKP]!#3}$43!yF~!yF&!th&!yFO!vk+!yFD43!yF0]!yF;]!#3}&R!#B<3!#B&+eQ2_Q!$+{$!$+h4!$KM72!$749!s>'3!$77CO!z}$4!$LdH!$8N1!s;+!%FDB45!$'^146O4S47!uZ245Q2bO4S48Q2oO2S49O2S4:!#D3:1KQ1Qfy!|f&1K!#73r1KO2S4;!|fI1K!|fr;!#73$4<!|fO1K!#73,4=!|k~!|k'<!|kU;!|kL=!|k/1K!|k:1KQ!#R<'_Q2aQ4!#7/91RQ1Vfu!yG'R!}J$!z^$>!wyb!#ZO14O1S4?O2S4@!w~GTQ4?!uP,S4A!{&nRO2S4B!{&JR!{&rBQ4@O3S4C!{&PR!v,$S4D!z}~!z}'C!z}UB!z}LD!z}0R!z};R!#?2&VO1!#Ei,47Q49!{/944Q46fq!{/&44!#?8r44O2S4E!yLI44!yLrE!#?8%F!yLO44!#?8%G!yL~!yL'F!yLUE!yLLG!yL/44!yL:44!yL&46!yL18Q2o!yL:5Q2bfm!yL'5!yLt5O2S4H!yLJ5!yLrH!yL&I!yLP5!yL&J!yL~!yL'I!yLUH!yLLJ!yL05!yL;5!#E^&b!yL02eQ2n!#L+9cQ2dfi!yL$X!#FO+c!so'd!so1gQ2m!#<l9bQ2ffe!#<l&b!z=s1bO2S4K!#;1Ib!z=rK!z=&L!#;1Ob!z=&M!z=~!z='L!z=UK!z=LM!#;1/b!#;1:b!yL'f!yL1hQ2l!yL:fQ1ifa!yL'fQ4>Q!#AWofO2S4N!yLJf!yLrN!#AW%O!yLPf!#AW%P!yL~!yL'O!yLUN!yLLP!yL0f!yL;f!#AW&i!yL1jQ2k!yL:jQ2if]!yL'j!#3rsjO2S4Q!yLJj!yLrQ!#3r%R!yLPj!#3r%S!yL~!yL'R!yLUQ!yLLS!yL0j!yL;j!#3r&!yL/!yC8lQ1mf\!yC'l!#VFslO2S4T!yCJl!yCrT!#VF%U!yCPl!#VF-V!yH~!yH'U!yHUT!yHLV!yH0l!yH;lQ!#fF%!#{?-O4O4Q2peO4O4i262Q5pB0126i272Q4!s2$7f1f0O2n21110!s#$12!s/&i281H!sK$8i292Q3!s2$9!sW=!sR':2Q2!s2$:!sRE;2Q1!s2$;!tW?<2P7!sL$<i2=2P6!s2$=!t+E>2P!ui%>!sRE?2P!v1%?!sRE@2P!v+%@!sREA2P!v+%A!sREB2P!v+%B!v+?C2DC!sL$Ci2D1D!s1$Di2E2WM!s2$Ei2F2MU!s2$Fi2G2C9!s2$Gi2H3C8'!s3$H!t021!t\5I2C!w<%I!sREJ2C!w\%J!sREK2C!w\%K!sR'0!sR<L3C4!u#%L!sSEM2C!w]%M!sREN2C!w]%N!u#EO3C1!tS%O!sSEP2R!wd%P!tSEQ2P!sR%Q!sRER1W!s1$Ri2S2m!t]%Si2T1m!s1$Ti2U1L!s1$Uo").
Qed.

(** ashz across a W apart from the shadow of every address ashz speaks of *)
Lemma ashz_frame : forall L cs W m m', munch W m m' ->
  (forall x, (AIMG_HI <= x < KLS \/ K_HIGH_MEM <= x < ATOP) -> 0 <= shad x < 2^64 /\ outside W (shad x)) ->
  ashz L cs m -> ashz L cs m'.
Proof.
  intros L cs W m m' MU HW AZ x R H1 H2. destruct (HW x R) as (B & O).
  rewrite (MU (wa (shad x))); [apply AZ; assumption|]. unfold wa. rewrite unsigned_lit by lia. exact O.
Qed.

(** the pointer array's words read back as the chunks' map begins *)
Lemma map_unsigned_mb : forall L cs order, Permutation order cs -> Forall (sec_wf1 L) cs ->
  map bv_unsigned (map (fun c0 => Z_to_bv 64 (sec_mb c0)) order) = map sec_mb order.
Proof.
  intros L cs order PERM WF. rewrite map_map. apply map_ext_in. intros c0 IN.
  assert (IN' : In c0 cs) by (eapply Permutation_in; [exact PERM| exact IN]).
  rewrite Forall_forall in WF. specialize (WF c0 IN'). pose proof ATOP_hi as ATHI.
  destruct c0 as [c1 n1| mb0 ms0 n0]; cbn [sec_wf1 sec_mb] in WF |- *; [contradiction|].
  destruct WF as (_ & AB & TP & SM & NR & PRI & _). unfold ablk, AIMG_HI, KLS in AB.
  pose proof (sec_facts n0 ltac:(lia) PRI) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- SM in MSR.
  apply unsigned_lit. lia.
Qed.

(** a well-formed secondary chunk and its shadow are apart from W5s's footprint: the frame, the spin lock's word, the
    thread's stats *)
Lemma sec_W0_disj : forall L mb ms n (spz lo : Z), sec_wf1 L (CSec mb ms n) -> alayout_ok L ->
  ATOP <= lo -> lo <= spz - 2096 ->
  disjoint_from [(spz - 2096, spz); (AddrAU.d__ZN6__asanL8instanceE + 680, AddrAU.d__ZN6__asanL8instanceE + 684); (al_t L + 2800, al_t L + 3168)] mb ms /\
  disjoint_from [(spz - 2096, spz); (AddrAU.d__ZN6__asanL8instanceE + 680, AddrAU.d__ZN6__asanL8instanceE + 684); (al_t L + 2800, al_t L + 3168)] (shad mb) (ms / 8).
Proof.
  intros L mb ms n spz lo WF ALO CEIL LO. cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & G4 & G5 & G6 & SCL).
  pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
  destruct SCL as (SCT & _). pose proof (ao_t _ ALO) as (_ & T1 & T2 & T3 & _).
  pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
  unfold ablk, sclr, KLS, AIMG_HI in *. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF. cbn [disjoint_from].
  Z.div_mod_to_equations. split; repeat split; lia.
Qed.

(** an image cell apart from the spin lock's word, against a footprint given as D *)
Local Ltac dimg D :=
  apply D; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Pos.add]; try unfold AINSTANCE; lia.

Section W5s.
  Hypothesis LDA : ARecycleS.lda_stmtA.

  Theorem qcrs_spec : ARecycleS.qcrs_stmtA.
  Proof.
    unfold ARecycleS.qcrs_stmtA. intros until sj. cbv zeta.
    intros ST CEIL LO MI ARL TP E0 E1 CBC NTH NLV WFS PERM UPA JPA ACH INST PZ SHZ AINS S16 M3 USJ LSJ RIMG RSTK RMB RSH RPA
      RS16 RTT RCX RSC KONT.
    subst a0 a1 tp. unfold ARecycleS.LDA_STK in LO. pose proof UPA as UPA0. box UPA0.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
    pose proof WFS as (ALO & WP & WR & WL & WB & WF1 & WD).
    assert (INch : In (CSec mb ms n) cs) by (eapply Permutation_in; [exact PERM| eapply nth_error_In; exact NTH]).
    assert (WFc : sec_wf1 L (CSec mb ms n)) by (rewrite Forall_forall in WF1; apply WF1; exact INch).
    destruct (ACH i (CSec mb ms n) NTH) as (lv & LV & CHc).
    assert (LVF : lv = false) by (destruct lv; [exfalso; apply NLV; apply LV; reflexivity| reflexivity]). subst lv.
    pose proof CHc as CHc0. cbn [asec_chunk] in CHc0.
    destruct CHc0 as (H1 & H2 & H3 & H4 & (b1 & ctx & H5 & B1 & B3 & CX) & H6 & S1 & S2 & S3).
    pose proof AINS as (I32 & I48 & I64 & I72 & I112 & I680 & I984 & I40 & I56).
    pose proof INST as (IP & (srt & ISRT) & IJ1 & IJ2 & ILK & IJ3).
    pose proof WFc as WFc0. cbn [sec_wf1] in WFc0. destruct WFc0 as (G1 & G2 & G3 & G4 & G5 & G6 & SCL).
    pose proof (sec_facts n ltac:(lia) G6) as (_ & _ & RSE & RSR & _ & NSE & _ & MSR & MSM & _). rewrite <- G4 in MSR, MSM.
    pose proof (ao_t _ ALO) as (TA1 & TA2 & TA3 & TA4 & TA5).
    pose proof (aobj_img _ _ (ao_ptr _ ALO) ltac:(lia)) as PIMG.
    pose proof (ao_ptr _ ALO) as (PA1 & PA2 & PA3 & PA4 & PA5).
    pose proof (aobj_img _ _ (ao_ctx _ ALO) ltac:(lia)) as CIMG.
    pose proof (ao_ctx _ ALO) as (CA1 & CA2 & CA3 & CA4 & CA5). box CA4. box CA5.
    (* the thread's cells GetCurrentThreadStats reads: they cross the steps and GetBlockBegin as cells *)
    pose proof M3 as (_ & _ & TIc & TKc & T88 & TSD & CTc & _ & _ & _ & _).
    assert (GR : 0 <= granules n /\ shad (mb + SEC_UOFF) = shad mb + 768 /\ 768 + granules n <= ms / 8).
    { unfold granules, SEC_UOFF. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div. clear -G1 G5 RSR NSE MSR MSM. Z.div_mod_to_equations. lia. }
    assert (SHB : 2147450880 <= shad mb /\ shad mb + ms / 8 <= 17594333495296).
    { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF. unfold ablk, AIMG_HI, KLS in G2. clear - G2 G3 ATHI MSR NSE RSR G5. Z.div_mod_to_equations. lia. }
    assert (GM : (addr! AIMG_HI) <= mb) by (unfold ablk, AIMG_HI, KLS in G2; lia).   (*               RETARGET: the image top; 11-15 had its numeral *)
    assert (LORD : Z.of_nat (length order) = a_nsec st) by (rewrite (Permutation_length PERM); exact WL).
    box G2. box SCL.
    unfold SEC_UOFF, AINSTANCE, AIMG_HI, ATP88, ATSD in *.
    norm_addr I32. norm_addr I48. norm_addr I64. norm_addr I72. norm_addr I112. norm_addr I680. norm_addr I984.
    norm_addr I40. norm_addr I56.
    box USJ. box TA4. box TA5.
    assert (LPL : Z.of_nat (length (map (fun c0 => Z_to_bv 64 (sec_mb c0)) order)) = a_nsec st)
      by (rewrite length_map; exact LORD).
    remember (map (fun c0 => Z_to_bv 64 (sec_mb c0)) order) as PL eqn:EPL.
    pose proof (ao_space _ ALO) as (SPA1 & SPA2).
    pose proof (alayout_space _ ALO) as (ASP1 & _ & _ & ASP4).
    word_range sp SPR.
    iprefix.
    pose proof (munch_refl [(bv_unsigned sp - 2096, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE + 680, AddrAU.d__ZN6__asanL8instanceE + 684);
                            (al_t L + 2800, al_t L + 3168)] m) as MU0.
    pose proof (munch_refl [(bv_unsigned sp - 2096, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE + 680, AddrAU.d__ZN6__asanL8instanceE + 684)] m) as MU5.
    pose proof (wmono_refl asegs m) as WM0.
    carve_frame 48%nat ST.
    (*               (   , proof only): the frame's seven steps one sentence each (do 7 step took 3.6 s u) *)
    step. step. step. step. step. step. step.  (* the frame *)
    step. step.                                (* mv s1,a1; mv s0,a0 *)
    step. step. step.                          (* auipc; add s3: the allocator; ld a0,32(s3): the space beginning *)
    step. step.                                (* li s4,1; sll s4,37 *)
    (* both ranges end at [a1115] with only a0 / a1 changed: walk the rest once *)
    lazymatch goal with
    | |- evtF ?segs ?RN ?Q (MS
        (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some ?r31) TEmpty) (Some ?r15) TEmpty) (Some ?r7)
           (TNode TEmpty (Some ?r23) TEmpty)) (Some ?r3) (TNode (TNode TEmpty (Some ?r19) TEmpty) (Some _)
           (TNode TEmpty (Some ?r27) TEmpty))) (Some ?r1) (TNode (TNode (TNode TEmpty (Some ?r17) TEmpty) (Some ?r9)
           (TNode TEmpty (Some ?r25) TEmpty)) (Some ?r5) (TNode (TNode TEmpty (Some ?r21) TEmpty) (Some ?r13)
           (TNode TEmpty (Some ?r29) TEmpty)))) None
         (TNode (TNode (TNode (TNode TEmpty (Some ?r16) TEmpty) (Some ?r8) (TNode TEmpty (Some ?r24) TEmpty)) (Some ?r4)
           (TNode (TNode TEmpty (Some ?r20) TEmpty) (Some ?r12) (TNode TEmpty (Some ?r28) TEmpty))) (Some ?r2)
           (TNode (TNode (TNode TEmpty (Some ?r18) TEmpty) (Some _) (TNode TEmpty (Some ?r26) TEmpty)) (Some ?r6)
           (TNode (TNode TEmpty (Some ?r22) TEmpty) (Some ?r14) (TNode TEmpty (Some ?r30) TEmpty)))))
        ?F _ ?fc ?rv ?mm ?ro) =>
        assert (CONT : forall y0 y1, evtF segs RN Q (MS (mkR r1 r2 r3 r4 r5 r6 r7 r8 r9 y0 y1 r12 r13 r14 r15 r16 r17 r18
                          r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31) F (Z_to_bv 64 (AddrAU.f__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE + 0x6c)) fc rv mm ro))
    end.
    2: { (* the chunk lies below the space (goal 1) or above it (goal 2): sec_clear against the reserve *)
      pose proof SCL as SCL'. unbox SCL'. destruct SCL' as (_ & _ & [RBL | RAB] & _).
      all: step; if_cases K0; zify_cond K0; try (exfalso; lia).                (* bltu a1,a0 *)
      1: apply CONT.
      step. step. if_cases K1; zify_cond K1; [apply CONT| exfalso; lia]. }   (* add a1,a0,s4; bgeu s1,a1 *)
    intros x0 x1. unfold mkR.
    step. step. step.                         (* add a0,s3,64; mv a1,s1; jal GetBlockBegin *)
    (* GetBlockBegin on p = the chunk's header: answers mb + 4096, the lock word back to 0 *)
    assert (NPOS : 0 < a_nsec st)
      by (pose proof (nth_error_Some order i) as NS; rewrite NTH in NS;
          assert (Nat.lt i (length order)) by (apply NS; discriminate); lia).
    pose proof (lock_cells _ I680 ILK) as LK4.
    name_sp sp (-48).
    lazymatch goal with |- evtF ?sg ?RN ?QQ ?ms0 =>
      apply (evtF_cut sg RN (evtF sg RN QQ) QQ ms0); [| intros ms' HH; exact HH] end.
    eapply lgbb_spec with (lo := lo) (p := mb + 6144 - 16) (B := al_ptr_array L) (n := a_nsec st)
      (nres := a_nres st) (mb := mb) (ms := ms) (nd := needed_size n) (idx := Z.of_nat i) (ws := PL).
    all: try (lazymatch goal with
      | |- stk _ _ _ _ => rewrite Hsp;
          match goal with H : stk asegs _ ?l ?x |- stk asegs _ ?l ?y => replace y with x by lia; exact H end
      | |- mem_inv _ _ => assumption
      | |- rw_cells _ _ _ [C1 _; C1 _; C2 _] => exact LK4
      | |- rw_cells _ _ _ [C8 (Z_to_bv 64 4096)] => exact I64
      | |- rw_cells _ _ _ [C8 _; C8 _; C8 _; C8 _] => exact H1
      | |- rw_cells _ _ _ [C8 _; C8 _] => exact I112
      | |- rw_cells _ _ _ [C8 _] => exact I72
      | |- u64arr _ _ _ _ => exact UPA
      | |- Z.of_nat (length _) = _ => exact LPL
      | |- nle _ _ _ = _ =>
          rewrite EPL, (map_unsigned_mb L cs order PERM WF1);
          eapply sec_nearest; [exact NTH| exact PERM| exact WF1| exact WD| clear - MSR NSE RSR G5; lia]
      | |- _ mod 4096 = 0 => exact G1
      | |- rng _ AddrAU.img_lo _ => exact RIMG
      | |- rng _ _ _ => first [rewrite Hsp; solve_rng | solve_rng]
      | |- ATOP <= _ => exact CEIL
      | |- _ + _ <= ATOP => first [exact G3 | clear - PA3 WR WB; lia]
      | |- 0 < _ => exact NPOS
      | |- _ <= _ < _ => clear - MSR NSE RSR G5; lia
      | |- _ <= _ => first [rewrite Hsp; clear - LO; lia | unfold AIMG_HI; clear - PIMG; lia
                            | unfold AIMG_HI; clear - GM; lia | clear - MSR NSE RSR G5; lia]
      end).
    intros m2 a1' a2' a3' a4' a5' a6' a7' t0' MUg WMg MIg STg LKg. unfold AINSTANCE in MUg, LKg.
    unname_sp.
    (* the running munch / wmono from m composed with GetBlockBegin's; the cells carried across it *)
    lazymatch type of MUg with munch _ ?m1 ?m2 =>
      assert (MU0g : munch [(bv_unsigned sp - 2096, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE + 680, AddrAU.d__ZN6__asanL8instanceE + 684);
                            (al_t L + 2800, al_t L + 3168)] m m2)
        by (eapply munch_trans; [exact MU0| eapply munch_weaken; [| exact MUg];
            intros xq OK; cbn [outside] in OK |- *; unfold AINSTANCE in *;
            destruct OK as (O1 & O2 & O3 & _); split; [lia| split; [lia| exact I]]]);
      assert (MU5g : munch [(bv_unsigned sp - 2096, bv_unsigned sp); (AddrAU.d__ZN6__asanL8instanceE + 680, AddrAU.d__ZN6__asanL8instanceE + 684)] m m2)
        by (eapply munch_trans; [exact MU5| eapply munch_weaken; [| exact MUg];
            intros xq OK; cbn [outside] in OK |- *; unfold AINSTANCE in *;
            destruct OK as (O1 & O2 & _); split; [lia| split; [lia| exact I]]]);
      assert (WM0g : wmono asegs m m2) by (eapply wmono_trans; [exact WM0| exact WMg]);
      clear MU0 MU5 WM0; rename MU0g into MU0; rename MU5g into MU5; rename WM0g into WM0;
      try clear ST; try match goal with H : mem_inv asegs m1 |- _ => clear H end;
      transport_after_call asegs m1 m2 MUg WMg; clear MUg WMg
    end.
    rename MIg into MI. rename STg into ST. replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) in ST by lia.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?v)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 v)) with (Z_to_bv 64 v) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    step. step. step.                          (* mv s2,a0; ld a0,32(s3); add a1,a0,s4 *)
    (* below the space: j [a1115]; above it: bgeu s2,a1 to [a1115]; both with the same state *)
    lazymatch goal with |- evtF ?sg ?RN ?QQ (MS ?R ?F _ ?fc ?rv ?mm ?ro) =>
      assert (CONT2 : evtF sg RN QQ (MS R F (Z_to_bv 64 (AddrAU.f__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE + 0x16c)) fc rv mm ro)) end.
    2: { pose proof SCL as SCL'. unbox SCL'. destruct SCL' as (_ & _ & [RBL | RAB] & _).
         all: step; if_cases K2; zify_cond K2; try (exfalso; lia).    (* bgeu s2,a0 *)
         all: try (step; try (if_cases K3; zify_cond K3; try (exfalso; lia))).
         all: exact CONT2. }

    step.                                      (* jal GetCurrentThreadStats *)
    call_sp (F_aalloc3.thread_stats_spec RNG (al_ctx L) (al_t L) lo);
      [match goal with H : stk asegs _ ?l ?x |- stk asegs _ ?l ?y => replace y with x by lia; exact H end
      | exact CEIL| clear - LO; lia| exact MI| reflexivity| exact TIc| exact TKc| exact T88| exact TSD| exact CTc
      | clear - CA2; lia| clear - CA3; lia| unboxed TA5| exact TA3|].
    try clear ST.
    match goal with H : stk asegs ?mm ?lq _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    try rename MI0 into MI.
    (* thread_stats.frees++, freed += n: the stats words 5 and 6 at al_t L + 2800 *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (USJ' : u64arr asegs mm (al_t L + 2800) sj)
        by (unbox USJ; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact USJ| exact MU5| exact WM0|]; rewrite LSJ;
            change (Z.of_nat 46) with 46; cbn [disjoint_from]; unbox TA5; unfold iclr, AIMG_LO, AIMG_HI in TA5;
            clear - TA5 TA3 CEIL LO; lia) end.
    clear USJ MU5. rename USJ' into USJ.
    lstep. lstep.                              (* lhu a1,2(s1); lwu a2,4(s1) *)
    aload USJ 6 (al_t L + 2800 + 48).          (* ld a3,48(a0) *)
    aload USJ 5 (al_t L + 2800 + 40).          (* ld a4,40(a0) *)
    zstep. zstep. rewrite ?Z.lor_0_l. zstep. zstep.   (* sll a1,a1,32; or a1,a1,a2; add a1,a1,a3; add a4,a4,1 *)
    (* only the space beginning and the lock word are needed past the stores; the rest is framed from m at the end *)
    clear I48 I64 I72 I112 I984 I40 I56 IP ISRT H1 H3 H5 S2 UPA TIc TKc T88 TSD CTc.
    box I32. box LKg.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (munch_refl [(al_t L + 2800, al_t L + 3168)] mm) as MU6;
      pose proof (wmono_refl asegs mm) as WM6 end.
    astore USJ 5.                              (* sd a4,40(a0) *)
    astore USJ 6.                              (* sd a1,48(a0) *)
    unbox I32. unbox LKg.
    trc MU6 WM6 I32 ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox TA5; unfold iclr, AIMG_LO, AIMG_HI in TA5;
                          clear - TA5; lia).
    trc MU6 WM6 LKg ltac:(cbn [disjoint_from cells_size csize Nat.add]; unbox TA5; unfold iclr, AIMG_LO, AIMG_HI in TA5;
                          clear - TA5; lia).
    clear MU6 WM6.
    step; if_cases K8; zify_cond K8; [exfalso; lia|].     (* beqz s2 *)
    step.                                      (* ld a1,32(s3) *)
    (* below the space: bltu to [a1115]; above it: s4 := a1 + s4, bgeu to [a1115]; s4 is reloaded there *)
    lazymatch goal with
    | |- evtF ?segs ?RN ?Q (MS
        (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some ?r31) TEmpty) (Some ?r15) TEmpty) (Some ?r7)
           (TNode TEmpty (Some ?r23) TEmpty)) (Some ?r3) (TNode (TNode TEmpty (Some ?r19) TEmpty) (Some ?r11)
           (TNode TEmpty (Some ?r27) TEmpty))) (Some ?r1) (TNode (TNode (TNode TEmpty (Some ?r17) TEmpty) (Some ?r9)
           (TNode TEmpty (Some ?r25) TEmpty)) (Some ?r5) (TNode (TNode TEmpty (Some ?r21) TEmpty) (Some ?r13)
           (TNode TEmpty (Some ?r29) TEmpty)))) None
         (TNode (TNode (TNode (TNode TEmpty (Some ?r16) TEmpty) (Some ?r8) (TNode TEmpty (Some ?r24) TEmpty)) (Some ?r4)
           (TNode (TNode TEmpty (Some _) TEmpty) (Some ?r12) (TNode TEmpty (Some ?r28) TEmpty))) (Some ?r2)
           (TNode (TNode (TNode TEmpty (Some ?r18) TEmpty) (Some ?r10) (TNode TEmpty (Some ?r26) TEmpty)) (Some ?r6)
           (TNode (TNode TEmpty (Some ?r22) TEmpty) (Some ?r14) (TNode TEmpty (Some ?r30) TEmpty)))))
        ?F _ ?fc ?rv ?mm ?ro) =>
        assert (CONT3 : forall y20, evtF segs RN Q (MS (mkR r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17
                          r18 r19 y20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31) F (Z_to_bv 64 (AddrAU.f__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE + 0x208)) fc rv mm ro))
    end.
    2: { pose proof SCL as SCL'. unbox SCL'. destruct SCL' as (_ & _ & [RBL | RAB] & _).
         all: step; if_cases K9; zify_cond K9; try (exfalso; lia).       (* bltu s2,a1 *)
         1: apply CONT3.
         step. step; if_cases K10; zify_cond K10; [apply CONT3| exfalso; lia]. }   (* add s4,a1,s4; bgeu s2,s4 *)
    intros y20. unfold mkR.
    step. step. step.                          (* add a0,s3,64; add a1,s3,688; mv a2,s2 *)
    do 6 step.                                 (* the reloads of ra, s0 .. s4 *)
    step.                                      (* add sp,sp,48 *)
    release_frame FR ST (bv_unsigned sp).
    step.                                      (* j Deallocate *)
    (* W8 on the chunk: ASec's representation at the end memory, framed from m through MU0 *)
    apply evtF_done. cbn [recycle_chunk].
    lazymatch goal with |- implS _ _ _ _ (MS _ _ _ _ _ ?mf _) => set (mF := mf) in * end.
    lazymatch type of MU0 with munch ?W0 _ _ =>
      assert (DIMG : forall A z, 0 <= z -> AddrAU.img_lo <= A -> A + z <= AddrAU.img_hi -> (A + z <= (AddrAU.d__ZN6__asanL8instanceE + 0x2a8) \/ (AddrAU.d__ZN6__asanL8instanceE + 0x2ac) <= A) ->
                     disjoint_from W0 A z)
        by (intros A z K0 A0 A1 A2; cbn [disjoint_from]; unbox TA5; unfold iclr, AIMG_LO, AIMG_HI in TA5;
            clear - K0 A0 A1 A2 TA5 CEIL LO ATLO; lia)
    end.
    assert (AARC : ARecycleS.asec_arr_rc L st cs order i mF).
    { unfold ARecycleS.asec_arr_rc. split; [exact PERM|]. split; [|split].
      - unbox UPA0. rewrite EPL in UPA0. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact UPA0| exact MU0| exact WM0|]. rewrite length_map, LORD.
        cbn [disjoint_from]. pose proof (ad_t_ptr _ ALO) as ATP'. unfold adisj in ATP'.
        clear - ATP' PA3 PIMG WR WB CEIL LO. lia.
      - eapply junk_frame; [exact JPA| exact MU0| exact WM0|]. intros _. cbn [disjoint_from].
        pose proof (ad_t_ptr _ ALO) as ATP'. unfold adisj in ATP'. clear - ATP' PA3 PIMG WR WB CEIL LO. lia.
      - intros j c0 NJ.
        assert (IN0 : In c0 cs) by (eapply Permutation_in; [exact PERM| eapply nth_error_In; exact NJ]).
        rewrite Forall_forall in WF1. pose proof (WF1 _ IN0) as WF0.
        destruct c0 as [c1 n1| mb0 ms0 n0]; [cbn in WF0; contradiction|].
        pose proof (sec_W0_disj L mb0 ms0 n0 (bv_unsigned sp) lo WF0 ALO CEIL ltac:(lia)) as (DJ1 & DJ2).
        destruct (Nat.eqb_spec j i) as [-> | NE].
        + rewrite NTH in NJ. injection NJ as <- <- <-.
          eapply asec_chunk_to_rc; [exact WFc|].
          eapply asec_chunk_frame'; [exact MU0| exact WM0| exact WFc| exact DJ1| exact DJ2| exact CHc].
        + idtac.
          destruct (ACH j _ NJ) as (lv & LVj & CHj). exists lv. split; [exact LVj|].
          eapply asec_chunk_frame'; [exact MU0| exact WM0| exact WF0| exact DJ1| exact DJ2| exact CHj]. }
    assert (AIN : asec_inst L mF).
    { pose proof INST as (KP & (srt' & KSRT) & KJ1 & KJ2 & _ & KJ3).
      pose proof (lock_cells_inv _ LKg) as (_ & L3).
      unfold asec_inst. refine (conj _ (conj _ (conj _ (conj _ (conj L3 _))))).
      - eapply cells_frame; [exact KP| exact MU0| exact WM0| dimg DIMG].
      - exists srt'. eapply cells_frame; [exact KSRT| exact MU0| exact WM0| dimg DIMG].
      - eapply junk_frame; [exact KJ1| exact MU0| exact WM0| intros _; dimg DIMG].
      - eapply junk_frame; [exact KJ2| exact MU0| exact WM0| intros _; dimg DIMG].
      - eapply junk_frame; [exact KJ3| exact MU0| exact WM0| intros _; dimg DIMG]. }
    assert (AP0 : aprim0 L mF).
    { unfold aprim0 in PZ |- *. eapply azero_frame; [exact PZ| exact MU0| exact WM0|]. intros _.
      pose proof (alayout_space _ ALO) as (SB1 & SB2 & _ & _). cbn [disjoint_from].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div. unbox TA4. clear - TA4 SB1 SB2 ATLO ATHI CEIL LO.
      unfold sclr, KLS, ASHOFF, K_REGION, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^32) with 4294967296.
      change (2^37) with 137438953472 in *. Z.div_mod_to_equations. lia. }
    assert (ASZ : ashz L cs mF).
    { eapply ashz_frame; [exact MU0| | exact SHZ]. intros xa RX. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. cbn [outside].
      unbox TA4. clear - RX TA4 ATLO ATHI CEIL LO. unfold sclr, KLS, AIMG_HI, K_HIGH_MEM, ASHOFF in *.
      Z.div_mod_to_equations. lia. }
    assert (AINF : ainstance L st mF).
    { pose proof AINS as (J32 & J48 & J64 & J72 & J112 & _ & J984 & J40 & J56).
      pose proof (lock_cells_inv _ LKg) as (L680 & _).
      unfold ainstance. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj L680 (conj _ (conj _ _)))))))).
      - eapply cells_frame; [exact J32| exact MU0| exact WM0| dimg DIMG].
      - eapply cells_frame; [exact J48| exact MU0| exact WM0| dimg DIMG].
      - eapply cells_frame; [exact J64| exact MU0| exact WM0| dimg DIMG].
      - eapply cells_frame; [exact J72| exact MU0| exact WM0| dimg DIMG].
      - eapply cells_frame; [exact J112| exact MU0| exact WM0| dimg DIMG].
      - eapply cells_frame; [exact J984| exact MU0| exact WM0| dimg DIMG].
      - eapply cells_frame; [exact J40| exact MU0| exact WM0| dimg DIMG].
      - eapply cells_frame; [exact J56| exact MU0| exact WM0| dimg DIMG]. }
    assert (S16F : exists s16 s24, rw_cells asegs mF (AINSTANCE + 688 + 16) [C8 s16; C8 s24]).
    { destruct S16 as (s16 & s24 & S16c). exists s16, s24.
      eapply cells_frame; [exact S16c| exact MU0| exact WM0| dimg DIMG]. }
    assert (M3F : F_aensure.m3_cells L mF).
    { eapply m3_cells_frame2; [exact M3| exact MU0| exact WM0| exact DIMG|].
      cbn [disjoint_from]. pose proof (ad_t_ctx _ ALO) as ATC. unfold adisj in ATC.
      clear - ATC CA3 CIMG CEIL LO. lia. }
    assert (ARLF : arelro mF)
      by (eapply arelro_frame; [exact MU0| exact ARL| apply DIMG; unfold ARELRO_LO, ARELRO_HI; lia]).
    eapply (LDA RNG R k Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ L st cs order i mb ms n
              (AINSTANCE + 688) lo _).
    all: try (lazymatch goal with
      | |- stk _ _ _ _ => exact ST
      | |- mem_inv _ _ => assumption
      | |- ATOP <= _ => exact CEIL
      | |- _ <= _ - ARecycleS.LDA_STK => unfold ARecycleS.LDA_STK; clear - LO; lia
      | |- nth_error _ _ = _ => exact NTH
      | |- asec_wf _ _ _ => exact WFS
      | |- ARecycleS.asec_arr_rc _ _ _ _ _ _ => exact AARC
      | |- asec_inst _ _ => exact AIN
      | |- aprim0 _ _ => exact AP0
      | |- ashz _ _ _ => exact ASZ
      | |- ainstance _ _ _ => exact AINF
      | |- ex _ => exact S16F
      | |- _ \/ _ => left; unfold AINSTANCE; clear - GM; lia
      | |- F_aensure.m3_cells _ _ => exact M3F
      | |- u64arr _ _ _ _ => exact USJ
      | |- length _ = _ => rewrite ?upd_length; exact LSJ
      | |- rng _ AddrAU.img_lo _ => exact RIMG
      | |- rng _ _ _ => first [assumption | solve_rng]
      | |- @eq word _ _ => reflexivity
      | |- @eq Z _ _ => reflexivity
      | |- arelro _ => exact ARLF
      | |- RSEC _ _ => exact RSC
      end).
    (* W8's continuation is KONT's: the footprint is W0 (this walk) then lda_W at sp (W8's), both inside KONT's *)
    intros st' cs' RNG' m' u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6
      FP EST PM WF' AA' AI' AP' AZ' MUL AIN' STS' M3' MI' ST'.
    eapply KONT; try eassumption.
    eapply munch_trans; [eapply munch_weaken; [| exact MU0] | eapply munch_weaken; [| exact MUL]].
    - intros xq OK. unfold ARecycleS.lda_W, ARecycleS.LDA_STK in OK. cbn [app outside] in OK |- *.
      destruct OK as (O1 & O2 & _ & _ & O5 & _). unfold AINSTANCE in O2.
      refine (conj _ (conj _ (conj _ I))); lia.
    - intros xq OK. unfold ARecycleS.lda_W, ARecycleS.LDA_STK in OK |- *. cbn [app outside] in OK |- *.
      destruct OK as (O1 & OR). split; [lia| exact OR].
  Qed.
End W5s.

End CANSEC1.

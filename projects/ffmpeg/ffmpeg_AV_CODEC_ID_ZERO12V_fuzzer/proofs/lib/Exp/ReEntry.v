(* Experiment 10: the generic engine RE-ENTRY lemma after a call.
   At a call the engine holds st_okB E S ms1.  The callee (by any contract) returns with registers regs2, FP state
   fx2 and memory m2.  post_bx COMPUTES the symbolic state to resume from:
     - pc := the return address; callee-saved registers keep their symbolic values, every other register becomes the
       fresh atom k + i (x0 stays 0);
     - each region keeps its base, extent and window; its chunks that meet the region's DROP list (offset ranges the
       callee may have written) are removed and the ADD chunks (the callee's post, stated over atoms >= k) appended;
     - facts are kept, plus new atom facts; the extension state (xregions, data windows) is dropped.
   env_post E k regs2 xv gives atoms < k their old values, k + i the returned register i, k + 32 + j the value xv j.
   The obligations left to the caller are per REGION (memory outside its drops unchanged, drops in the window
   writable, ADD chunks valid), not per chunk.  Generic in the segments: no image, no binary. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX ExtLin ExtMem ExtBDef ExtBSnd ExtBBridge.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
Import ListNotations.
Open Scope Z_scope.

Definition cs_b (i : nat) : bool :=
  Nat.eqb i 2 || Nat.eqb i 3 || Nat.eqb i 4 || Nat.eqb i 8 || Nat.eqb i 9 || (Nat.leb 18 i && Nat.leb i 27).
Definition post_regs (sr : list sv) (k : nat) : list sv :=
  map (fun i => if cs_b i then nth i sr (SLit 0) else SOff (k + i) 0) (seq 0 32).
Definition indrop (dr : list (Z * Z)) (o : Z) : bool := existsb (fun p => (fst p <=? o) && (o <? snd p)) dr.
Definition keep_chunk (dr : list (Z * Z)) (c : chunk) : bool :=
  negb (existsb (fun p => (c_off c <? snd p) && (fst p <? c_off c + c_len c)) dr).
Definition post_region (p : region * (list (Z * Z) * list chunk)) : region :=
  let '(r, (dr, ad)) := p in
  mkRegion (r_base r) (r_lo r) (r_hi r) (r_wlo r) (r_whi r) (List.filter (keep_chunk dr) (r_chunks r) ++ ad).
Definition post_mem (rs : smem) (cs : list (list (Z * Z) * list chunk)) : smem := map post_region (combine rs cs).
Definition post_bx (s : bx) (ra : Z) (k : nat) (cs : list (list (Z * Z) * list chunk)) (nr : smem) (nfa : list (nat * afact)) : bx :=
  let ss := bss s in let G := ss_facts ss in
  BX (SX (mkSST ra (post_regs (ss_regs ss) k) (ss_fregs ss) (post_mem (ss_mem ss) cs ++ nr) None
            (mkFacts (nfa ++ f_atoms G) (f_conds G) (f_alias G))) xnil) [] [] [] (Nat.max (bx_fl s) (k + 64)).
Definition env_post (E : env) (k : nat) (regs2 : bvmap 5 word) (xv : nat -> word) : env :=
  mkEnv (fun n => if Nat.ltb n k then ew E n
                  else if Nat.ltb n (k + 32) then getr regs2 (Z_to_bv 5 (Z.of_nat (n - k))) else xv (n - (k + 32))%nat)
        (ed E).

Lemma env_post_agree : forall E k regs2 xv, env_agree k E (env_post E k regs2 xv).
Proof.
intros E k regs2 xv. split; [|reflexivity]. intros n Hn. unfold env_post. cbn [ew]. destruct (Nat.ltb n k) eqn:H; [reflexivity|].
apply Nat.ltb_ge in H. lia.
Qed.
Lemma env_post_reg : forall E k regs2 xv i, (i < 32)%nat ->
  ew (env_post E k regs2 xv) (k + i) = getr regs2 (Z_to_bv 5 (Z.of_nat i)).
Proof.
intros E k regs2 xv i Hi. unfold env_post. cbn [ew]. destruct (Nat.ltb (k + i) k) eqn:H1; [apply Nat.ltb_lt in H1; lia|].
destruct (Nat.ltb (k + i) (k + 32)) eqn:H2; [|apply Nat.ltb_ge in H2; lia]. replace (k + i - k)%nat with i by lia. reflexivity.
Qed.
Lemma env_post_x : forall E k regs2 xv j, ew (env_post E k regs2 xv) (k + 32 + j) = xv j.
Proof.
intros E k regs2 xv j. unfold env_post. cbn [ew]. destruct (Nat.ltb (k + 32 + j) k) eqn:H1; [apply Nat.ltb_lt in H1; lia|].
destruct (Nat.ltb (k + 32 + j) (k + 32)) eqn:H2; [apply Nat.ltb_lt in H2; lia|]. replace (k + 32 + j - (k + 32))%nat with j by lia. reflexivity.
Qed.

Lemma ridx_bv' : forall r : reg, Z_to_bv 5 (Z.of_nat (ridx r)) = r.
Proof.
intros r. destruct (reg_cases r) as (m & Hlt & ->). do 32 (destruct m as [|m]; [vm_compute; reflexivity|]). lia.
Qed.
Lemma ridx_lt : forall r : reg, (ridx r < 32)%nat.
Proof. intros r. unfold ridx. pose proof (bv_unsigned_in_range _ r) as Hr. change (bv_modulus 5) with 32 in Hr. lia. Qed.
Lemma nth_post_regs : forall sr k i, (i < 32)%nat ->
  nth i (post_regs sr k) (SLit 0) = if cs_b i then nth i sr (SLit 0) else SOff (k + i) 0.
Proof.
intros sr k i Hi. do 32 (destruct i as [|i]; [reflexivity|]). lia.
Qed.
Lemma denot_off0' : forall E n, sv_denot E (SOff n 0) = ew E n.
Proof. exact denot_off0. Qed.

Lemma regions_wf_all : forall rs, regions_wf rs = true -> forallb region_wf rs = true.
Proof. induction rs as [|r rs IH]; cbn; intros H; [reflexivity|]. apply andb_prop in H as [H1 H2]. rewrite H1, (IH H2). reflexivity. Qed.

Section s.
Variable segs : list Segment.

(* chunk bytes outside all drops *)
Lemma keep_not_drop : forall dr c i, keep_chunk dr c = true -> 0 <= i < c_len c -> indrop dr (c_off c + i) = false.
Proof.
intros dr c i Hk Hi. unfold keep_chunk in Hk. apply negb_true_iff in Hk. unfold indrop.
apply not_true_iff_false. intros Hx. apply existsb_exists in Hx as (p & Hin & Hp).
assert (Hq : existsb (fun p => (c_off c <? snd p) && (fst p <? c_off c + c_len c)) dr = true).
{ apply existsb_exists. exists p. split; [exact Hin|]. apply andb_prop in Hp as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  apply andb_true_intro. split; apply Z.ltb_lt; lia. }
rewrite Hq in Hk. discriminate.
Qed.

Lemma In_combine_post : forall rs cs r', In r' (post_mem rs cs) -> exists r dr ad, In (r, (dr, ad)) (combine rs cs) /\
  r' = post_region (r, (dr, ad)).
Proof.
intros rs cs r' H. unfold post_mem in H. apply in_map_iff in H as ([r [dr ad]] & <- & Hin). exists r, dr, ad. split; [exact Hin | reflexivity].
Qed.

Lemma pd_post : forall E E' rs cs, length cs = length rs ->
  (forall r, In r rs -> base_val E' (r_base r) = base_val E (r_base r)) ->
  pairwise_disjoint E rs -> pairwise_disjoint E' (post_mem rs cs).
Proof.
intros E E' rs. induction rs as [|r rs IH]; intros cs Hl Hb Hp; destruct cs as [|[dr ad] cs]; cbn in Hl |- *; try (exact I); try discriminate.
destruct Hp as [Ha Hp]. split.
- clear IH Hp. assert (Hb' : forall r', In r' rs -> base_val E' (r_base r') = base_val E (r_base r')) by (intros r' H; apply Hb; right; exact H).
  assert (Hr : base_val E' (r_base r) = base_val E (r_base r)) by (apply Hb; left; reflexivity).
  clear Hb. revert cs Hl. induction rs as [|r2 rs IH2]; intros cs Hl; destruct cs as [|[dr2 ad2] cs]; cbn in Hl |- *; try exact I; try discriminate.
  destruct Ha as [Ha1 Ha2]. split.
  + unfold extent_disjoint in *. cbn. rewrite Hr, (Hb' r2 (or_introl eq_refl)). exact Ha1.
  + apply IH2; [exact Ha2 | intros r' H; apply Hb'; right; exact H | lia].
- apply IH; [lia | intros r' H; apply Hb; right; exact H | exact Hp].
Qed.

Lemma all_disjoint_app : forall E r a b, all_disjoint E r a -> all_disjoint E r b -> all_disjoint E r (a ++ b).
Proof. intros E r a b. induction a as [|x a IH]; cbn; [tauto|]. intros [H1 H2] H3. split; [exact H1 | exact (IH H2 H3)]. Qed.
Lemma all_disjoint_of : forall E r b, (forall y, In y b -> extent_disjoint E r y) -> all_disjoint E r b.
Proof. intros E r b. induction b as [|y b IH]; cbn; [tauto|]. intros H. split; [apply H; left; reflexivity | apply IH; intros z Hz; apply H; right; exact Hz]. Qed.
Lemma pairwise_disjoint_app : forall E a b, pairwise_disjoint E a -> pairwise_disjoint E b ->
  (forall x y, In x a -> In y b -> extent_disjoint E x y) -> pairwise_disjoint E (a ++ b).
Proof.
intros E a b. induction a as [|x a IH]; cbn; [tauto|]. intros [H1 H2] Hb Hx. split.
- apply all_disjoint_app; [exact H1|]. apply all_disjoint_of. intros y Hy. apply Hx; [left; reflexivity | exact Hy].
- apply IH; [exact H2 | exact Hb | intros x' y Hx' Hy; apply Hx; [right; exact Hx' | exact Hy]].
Qed.

Context {fx1 : FPState}.
Theorem reentry : forall (fx2 : FPState) E S ms1 regs2 pcw (m2 : word -> option byte) ra k cs nr nfa xv,
  st_okB segs E S ms1 ->
  ss_atoms_ltF k (bss S) = true ->
  length cs = length (ss_mem (bss S)) ->
  regions_wf (post_mem (ss_mem (bss S)) cs ++ nr) = true ->
  pcw = Z_to_bv 64 ra ->
  frm_zero (@fp_csr fx2) ->
  (forall r, reg_get (@fp_regs fx2) r = reg_get (ms_fregs ms1) r) ->
  (forall i, (i < 32)%nat -> cs_b i = true -> getr regs2 (Z_to_bv 5 (Z.of_nat i)) = getr (ms_regs ms1) (Z_to_bv 5 (Z.of_nat i))) ->
  (forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss S)) cs) -> forall o, r_lo r <= o < r_hi r -> indrop dr o = false ->
     mbyte segs m2 (base_val E (r_base r) + o) = mbyte segs (ms_mem ms1) (base_val E (r_base r) + o) /\
     (writable_at segs (ms_mem ms1) (base_val E (r_base r) + o) <-> writable_at segs m2 (base_val E (r_base r) + o))) ->
  (forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss S)) cs) -> forall o, r_wlo r <= o < r_whi r -> indrop dr o = true ->
     writable_at segs m2 (base_val E (r_base r) + o)) ->
  (forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss S)) cs) ->
     Forall (chunk_ok segs (env_post E k regs2 xv) m2 (base_val E (r_base r))) ad) ->
  Forall (region_ok segs (env_post E k regs2 xv) m2) nr ->
  pairwise_disjoint (env_post E k regs2 xv) nr ->
  (forall r y, In r (ss_mem (bss S)) -> In y nr -> extent_disjoint (env_post E k regs2 xv) r y) ->
  atoms_ok (env_post E k regs2 xv) nfa ->
  st_okB segs (env_post E k regs2 xv) (post_bx S ra k cs nr nfa) (@mkst fx2 regs2 pcw m2 (seg_rom segs)).
Proof.
intros fx2 E S ms1 regs2 pcw m2 ra k cs nr nfa xv [[HF _] _] Hat Hlen Hwf Hpc Hfrm Hfr Hcs HM HW HA Hnr Hnd Hnx Hnf.
set (E' := env_post E k regs2 xv). assert (AG : env_agree k E E') by apply env_post_agree.
destruct HF as (Hfo & Hpc1 & Hsv & Hrv & Hfz & Hrom & Hrg & (Hwf1 & Hro & Hpd) & Hfa).
unfold ss_atoms_ltF, ss_atoms_lt in Hat. repeat rewrite andb_true_iff in Hat. destruct Hat as ((((Har & Ham) & Haf) & _) & Hafr).
assert (Hbase : forall r, In r (ss_mem (bss S)) -> base_val E' (r_base r) = base_val E (r_base r)).
{ intros r Hin. apply (base_val_agree k E E' _ AG). unfold mem_atoms_lt in Ham. rewrite forallb_forall in Ham.
  pose proof (Ham r Hin) as H. unfold region_atoms_lt in H. apply andb_prop in H as [H _]. exact H. }
split; [split|]; [| | split; [constructor | split; constructor]].
- (* st_okF *)
  split; [|split; [cbn; exact Hpc|split; [reflexivity|split; [reflexivity|split; [exact Hfrm|split; [reflexivity|split]]]]]].
  + (* FP registers *)
    intros r. cbn [ms_fregs mkst bss sx_ss bx_e post_bx ss_fregs]. rewrite Hfr.
    apply (fregs_ok_agree k E E' _ _ AG Hafr Hfo).
  + (* integer registers *)
    intros r. cbn [ms_regs mkst bss sx_ss bx_e post_bx ss_regs]. unfold sr_get.
    destruct (bv_eqb r 0) eqn:H0.
    { unfold getr. rewrite H0. reflexivity. }
    pose proof (ridx_lt r) as Hlt. rewrite nth_post_regs by exact Hlt.
    destruct (cs_b (ridx r)) eqn:Hc.
    * rewrite <- (ridx_bv' r) at 1. rewrite (Hcs _ Hlt Hc), ridx_bv'.
      rewrite (Hrg r). unfold sr_get. rewrite H0. symmetry. apply (sv_denot_agree k E E' _ AG).
      apply (sr_get_atoms k (ss_regs (bss S)) r) in Har. unfold sr_get in Har. rewrite H0 in Har. exact Har.
    * rewrite denot_off0'. unfold E'. rewrite (env_post_reg E k regs2 xv _ Hlt), ridx_bv'. reflexivity.
  + split; [split; [|split]|].
    * exact Hwf.
    * (* regions *)
      apply Forall_app. split; [|exact Hnr].
      rewrite Forall_forall. intros r' Hin. destruct (In_combine_post _ _ _ Hin) as (r & dr & ad & Hc & ->).
      pose proof (in_combine_l _ _ _ _ Hc) as Hr. rewrite Forall_forall in Hro. destruct (Hro r Hr) as (B1 & B2 & Bw & Bc).
      pose proof (proj1 (forallb_forall _ _) (regions_wf_all _ Hwf1) r Hr) as Hrwf.
      unfold region_wf in Hrwf. apply andb_prop in Hrwf as [Hrwf Hci]. apply andb_prop in Hrwf as [Hlh Hwin]. apply Z.leb_le in Hlh.
      rewrite forallb_forall in Hci.
      unfold region_ok. cbn [post_region r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite (Hbase r Hr).
      split; [exact B1|]. split; [exact B2|]. split.
      -- intros o Ho. destruct (indrop dr o) eqn:Hd; [exact (HW r dr ad Hc o Ho Hd)|].
         apply orb_prop in Hwin as [Hx|Hx]; [apply Z.leb_le in Hx; lia|].
         apply andb_prop in Hx as [Hx1 Hx2]. apply Z.leb_le in Hx1. apply Z.leb_le in Hx2.
         apply (proj1 (proj2 (HM r dr ad Hc o ltac:(lia) Hd))). apply Bw. exact Ho.
      -- rewrite Forall_app. split; [| exact (HA r dr ad Hc)].
         rewrite Forall_forall in Bc |- *. intros ch Hch. apply (proj1 (filter_In (keep_chunk dr) ch (r_chunks r))) in Hch as [Hch Hk].
         pose proof (Hci ch Hch) as Hi. unfold chunk_inside in Hi. apply andb_prop in Hi as [Hi _]. apply andb_prop in Hi as [Hi1 Hi2].
         apply Z.leb_le in Hi1. apply Z.leb_le in Hi2.
         intros i Hil. destruct (Bc ch Hch i Hil) as (b & Hb1 & Hb2). exists b. split.
         ++ rewrite (cbyte_agree segs k E E') by (exact AG || (unfold mem_atoms_lt in Ham; rewrite forallb_forall in Ham;
              pose proof (Ham r Hr) as H; unfold region_atoms_lt in H; apply andb_prop in H as [_ H];
              rewrite forallb_forall in H; exact (H ch Hch))). exact Hb1.
         ++ change (ms_mem _) with m2. replace (base_val E (r_base r) + c_off ch + i) with (base_val E (r_base r) + (c_off ch + i)) by lia.
            rewrite (proj1 (HM r dr ad Hc (c_off ch + i) ltac:(lia) (keep_not_drop dr ch i Hk Hil))).
            replace (base_val E (r_base r) + (c_off ch + i)) with (base_val E (r_base r) + c_off ch + i) by lia. exact Hb2.
    * apply pairwise_disjoint_app; [exact (pd_post E E' _ cs Hlen Hbase Hpd) | exact Hnd|].
      intros x y Hx Hy. destruct (In_combine_post _ _ _ Hx) as (r & dr & ad & Hc & ->).
      exact (Hnx r y (in_combine_l _ _ _ _ Hc) Hy).
    * (* facts *)
    destruct (facts_ok_agree k E E' _ AG Haf Hfa) as (F1 & F2 & F3).
    split; [cbn; exact (atoms_ok_app E' _ _ Hnf F1)|]. split; [exact F2 | exact F3].
- (* extension state: empty *)
  split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
Qed.
End s.

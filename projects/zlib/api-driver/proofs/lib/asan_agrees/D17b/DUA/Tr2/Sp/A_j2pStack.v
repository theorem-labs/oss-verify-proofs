(* main's argv at its entry, from the initial stack; its shadow is the start-up's zeroed stack shadow band
   (A_j2pStk.j_stack_sh0). In the launch-block form (InitMem): the strings sit at the stack top, from str_base = top - 8 -
   the string bytes (argv, envp, the exec name); the pointer cells at usp + 8 / usp + 16 come from j2at's j_argv
   (MainEntry.argv_cells); the strings from j_hid on the hidden block [str_base, top) (MainEntry.launch_strings, AsanInit's
   pieces); the bounds from the launch hypotheses (MainEntry.launch_bounds). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry AsanInit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a Segs6a Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA ShadowWrA LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

(**             the run's launch hypotheses (replace 11-15's fits_of_valid) *)
Lemma launch_of_valid : forall segs pc ph en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  valid_sp (en_sp en) /\ entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.
Proof.
  intros segs pc ph [sp brk mb dr] inp H Hi. rewrite (TopLevel.valid_entry_either _ _ _ _ _ _ _ _ Hi) in H.
  destruct H as (Hsp & _ & _ & _ & LOK). split; assumption.
Qed.

(** the first two string pointers of the initial stack *)
Lemma str_ptrs_01 : forall base (l : list (list byte)), (1 <= length l)%nat ->
  nth_error (str_ptrs base l) 0 = Some base /\
  ((2 <= length l)%nat -> nth_error (str_ptrs base l) 1 = Some (base + Z.of_nat (length (nth 0 l [])) + 1)).
Proof. intros base [|a0 [|a1 l]] H; cbn in *; [lia | split; [reflexivity | lia] | split; reflexivity]. Qed.

(** a fact's bytes above the image are writable ones (outside the image the view is the overlay) *)
Lemma hi_ro_rw : forall (m : mem) A bs, bytes_at asegs m A bs -> AddrA.img_hi <= A ->
  rw_cells asegs m A [CB (length bs) bs].
Proof.
  intros m A bs HB HA. pose proof HB as (B0 & B1 & B2). split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact HB.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|]. intros i Hi.
    specialize (B2 (Z.to_nat i) ltac:(lia)). replace (A + Z.of_nat (Z.to_nat i)) with (A + i) in B2 by lia.
    rewrite AImg.ref_wview_overlay by (rewrite wa_unsigned by lia; lia).
    rewrite AImg.ref_mrd_overlay in B2 by (rewrite wa_unsigned by lia; lia).
    rewrite B2. intro E. apply nth_error_None in E. lia.
Qed.

Section JSTACK.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  (*             the launch hypotheses (launch_of_valid + valid_input_either), in place of 11-15's HFIT *)
  Hypothesis HSP : valid_sp (en_sp en).
  Hypothesis HVA : valid_argv (in_argv inp).
  Hypothesis HVE : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.

  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation ARGV := (in_argv inp).
  Local Notation ENVP := (in_envp inp).
  Local Notation TOP := (bv_unsigned (ed_top (en_draw en))).
  Local Notation SB := (InitMem.str_base (ed_top (en_draw en)) (in_argv inp) (in_envp inp) (in_execfn inp)).
  Local Notation m0 := (MainEntry.launch_mem en inp).

  (** m is the launch block on the hidden block *)
  Lemma j_wrap_bytes : forall A bs, (forall i, (i < length bs)%nat -> MainEntry.hidden_arg en inp (A + Z.of_nat i)) ->
    bytes_at asegs m0 A bs -> bytes_at asegs m A bs.
  Proof.
    intros A bs HH (B0 & B1 & B). split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (B i Hi).
    unfold mrd. rewrite (j_hid _ _ _ _ _ _ J _ (HH i Hi)). reflexivity.
  Qed.

  (** the launch block's bounds *)
  Lemma j_bounds :
    usp + 8 * Z.of_nat (length ARGV) + 8 * Z.of_nat (length ENVP) + 472 <= SB
    /\ SB + total_arg_bytes ARGV + 9 <= TOP /\ TOP <= 2 ^ 47 /\ 0x7fff80000000 <= usp
    /\ 1 <= Z.of_nat (length ARGV) <= 1024.
  Proof. exact (MainEntry.launch_bounds en inp HSP HVA HVE LOK). Qed.

  Lemma j_usp_lo : 8388608 <= usp.
  Proof. pose proof j_bounds as (_ & _ & _ & U & _). lia. Qed.

  (** the strings' block [str_base, top) is hidden *)
  Lemma j_str_hid : forall a, SB <= a < TOP -> MainEntry.hidden_arg en inp a.
  Proof. intros a Ha. unfold MainEntry.hidden_arg. cbv zeta. right. right. exact Ha. Qed.

  (** argv[i]'s string at str_base + off: its bytes, NUL-terminated, in m *)
  Lemma j_argv_bytes : forall i a, nth_error ARGV i = Some a ->
    exists off, nth_error (str_ptrs SB ARGV) i = Some (SB + off)
      /\ 0 <= off /\ off + Z.of_nat (length a) + 1 <= total_arg_bytes ARGV
      /\ bytes_at asegs m (SB + off) (a ++ [Z_to_bv 8 0]).
  Proof.
    intros i a Hn. destruct (str_ptrs_nth ARGV SB i a Hn) as (off & Hp & Ho & Ht & Hf).
    exists off. split; [exact Hp|]. split; [exact Ho|]. split; [exact Ht|].
    pose proof (proj1 (MainEntry.launch_strings en inp HSP HVA HVE LOK)) as B6.
    pose proof (flatten_strings_length ARGV) as FL.
    pose proof (bytes_at_slice asegs m0 SB (flatten_strings ARGV) (Z.to_nat off) (length a + 1) B6 ltac:(lia)) as B.
    rewrite Hf in B. replace (SB + Z.of_nat (Z.to_nat off)) with (SB + off) in B by lia.
    apply j_wrap_bytes; [|exact B].
    intros k Hk. rewrite length_app in Hk. cbn [length] in Hk. apply j_str_hid.
    pose proof j_bounds as (_ & S2 & _). lia.
  Qed.

  (** a zero shadow over [p, p + n) on the stack (the start-up's zeroed band) *)
  Lemma j_shz_stack : forall p n, usp <= p -> p + n <= 2 ^ 47 -> 0 < n -> shz psegs m p n.
  Proof.
    intros p n H1 H2 H3. pose proof j_usp_lo as UL.
    pose proof (j_Vsp _ _ _ _ _ _ J) as SP. pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6.
    exists 0. split; [left; reflexivity|]. rewrite shz_bytes_zero by lia.
    unfold u8ro. split; [unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                         Z.div_mod_to_equations; lia|].
    unfold nshz. rewrite repeat_length.
    assert (NB : Z.of_nat (Z.to_nat (Z.shiftr (p + n - 1) 3 - Z.shiftr p 3 + 1))
                 = (p + n - 1) / 8 - p / 8 + 1)
      by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); reflexivity).
    split; [rewrite NB; unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
            change (2 ^ 64) with 18446744073709551616; change (2 ^ 47) with 140737488355328 in H2;
            Z.div_mod_to_equations; lia|].
    intros i Hi. rewrite nth_error_repeat by lia.
    assert (Hi' : Z.of_nat i < (p + n - 1) / 8 - p / 8 + 1) by (rewrite <- NB; lia).
    rewrite AImg.ref_mrd_overlay.
    - apply (j_stack_sh0 en inp w V m mo J). unfold j_shlo, shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. change (2 ^ 47) with 140737488355328 in H2. Z.div_mod_to_equations. lia.
    - rewrite wa_unsigned; unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        change (2 ^ 64) with 18446744073709551616; change (2 ^ 47) with 140737488355328 in H2;
        Z.div_mod_to_equations; lia.
  Qed.

  (** a pointer cell above usp, from its bytes *)
  Lemma ro8_cell : forall A A' x x', bytes_at asegs m A (word_to_le_bytes 8 (Z_to_bv 64 x)) -> AddrA.img_hi <= A ->
    A = A' -> x = x' -> rw_cells psegs m A' [C8 (Z_to_bv 64 x')].
  Proof.
    intros A A' x x' HB HA <- <-. apply (rw_cells_recast asegs m A [CB 8 (word_to_le_bytes 8 (Z_to_bv 64 x))]).
    - change 8%nat with (length (word_to_le_bytes 8 (Z_to_bv 64 x))) at 1. apply hi_ro_rw; assumption.
    - cbn; repeat split; exact I.
    - reflexivity.
    - reflexivity.
  Qed.

  (**             the argv pointer cells, from j_argv (MainEntry.argv_cells) *)
  Lemma j_cell0 : rw_cells psegs m (usp + 8) [C8 (Z_to_bv 64 SB)].
  Proof.
    pose proof (j_argv _ _ _ _ _ _ J) as AC. unfold MainEntry.argv_cells in AC. cbv zeta in AC. destruct AC as [C0 _].
    pose proof j_bounds as (_ & _ & _ & U & LA).
    unfold InitMem.argv_ptrs in C0.
    rewrite (AsanInit.str_ptrs_hd (en_sp en) (en_sp en) inp (en_draw en) SB ARGV ltac:(lia)) in C0.
    apply (ro8_cell _ _ _ _ C0); [lia | reflexivity | reflexivity].
  Qed.

  Lemma j_cell1 : length ARGV = 2%nat ->
    rw_cells psegs m (usp + 16) [C8 (Z_to_bv 64 (SB + Z.of_nat (length (nth 0 ARGV [])) + 1))].
  Proof.
    intros HL.
    pose proof (j_argv _ _ _ _ _ _ J) as AC. unfold MainEntry.argv_cells in AC. cbv zeta in AC. destruct AC as [_ C1].
    pose proof j_bounds as (_ & _ & _ & U & LA).
    unfold InitMem.argv_ptrs in C1.
    rewrite (AsanInit.str_ptrs_2nd (en_sp en) (en_sp en) inp (en_draw en) SB ARGV ltac:(lia)) in C1.
    apply (ro8_cell _ _ _ _ C1); [lia | reflexivity | reflexivity].
  Qed.

  (**         B7 gap 3 (b), proposed: a range above usp, 8 bytes clear of the top: HighMem, and its 64-aligned
      window's shadow writable (the start-up's stack band) *)
  Lemma j_win_stack : forall p n, usp + 8 <= p -> p + n + 8 <= 2 ^ 47 -> 0 < n -> Callee6a.asan_win m p n.
  Proof.
    intros p n H1 H2 H3. pose proof (j_usp _ _ _ _ _ _ J) as (U1 & U2).
    pose proof (j_Vsp _ _ _ _ _ _ J) as SP. pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6.
    change (2 ^ 47) with 140737488355328 in H2.
    split; [unfold amem_rng, HIGHMEM_LO; right; change (2 ^ 47) with 140737488355328; lia|].
    split; [change (2 ^ 40) with 1099511627776; lia|].
    exists (64 * (p / 64)), (64 * ((p + n + 63) / 64)).
    split; [rewrite Z.mul_comm; apply Z.mod_mul; lia|]. split; [rewrite Z.mul_comm; apply Z.mod_mul; lia|].
    split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with asegs.
    apply (j_shw en inp w V m mo J); [| change (2 ^ 47) with 140737488355328 | ]; Z.div_mod_to_equations; lia.
  Qed.

  (**         B7 gap 4, proposed (                  YES): the alignment slack after a string's NUL in the argv
      strings: launch-block bytes (the next strings, the exec name or the slot under top) inside the hidden block *)
  Lemma j_slack : forall RNG P E,
    SB <= P <= E /\ E <= SB + total_arg_bytes ARGV ->
    rng RNG SB (total_arg_bytes ARGV + 8) -> StderrW0A.str_slackA RNG m P E.
  Proof.
    intros RNG P E HE RA.
    pose proof (Z.mod_pos_bound (- E) 8 ltac:(lia)) as K8.
    destruct (proj2 (MainEntry.launch_strings en inp HSP HVA HVE LOK)) as (img & B & BL).
    pose proof j_bounds as (S1 & S2 & S3 & S4 & S5).
    assert (EU : usp <= E) by lia.
    pose proof (bytes_at_slice asegs m0 usp img (Z.to_nat (E - usp)) (Z.to_nat ((- E) mod 8)) B ltac:(lia)) as BS.
    replace (usp + Z.of_nat (Z.to_nat (E - usp))) with E in BS by lia.
    exists (firstn (Z.to_nat ((- E) mod 8)) (skipn (Z.to_nat (E - usp)) img)).
    split.
    { rewrite firstn_length, length_skipn. lia. }
    split.
    { apply j_wrap_bytes; [|exact BS].
      intros k Hk. rewrite firstn_length, length_skipn in Hk. apply j_str_hid. lia. }
    split.
    { eapply rng_sub; [exact RA| lia| lia]. }
    lia.
  Qed.

  (** main's argv (A_mainStmt's amain_argvA): argv[0] always, argv[1] when argc = 2; the footprint over the strings
      and their shadow windows is the caller's (any range on the stack image) *)
  Lemma j_amp_argv : forall RNG,
    rng RNG SB (total_arg_bytes ARGV + 8) ->   (*         B7 gap 4: + 8, the slack *)
    CalleeF6a.win_shad_rng RNG SB (total_arg_bytes ARGV + 8) ->
    A_mainStmt.amain_argvA RNG m usp ARGV.
  Proof.
    intros RNG RS WS.
    assert (HR : forall p n, SB <= p -> 0 <= n -> p + n <= SB + total_arg_bytes ARGV ->
                   rng RNG p n /\ CalleeF6a.win_shad_rng RNG p n).
    { intros p n H1 H2 H3. split; [eapply rng_sub; [exact RS| lia | lia]|].
      unfold CalleeF6a.win_shad_rng in *. eapply rng_sub; [exact WS| |].
      - unfold shad, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - unfold shad, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    pose proof HVA as (VA1 & VA2 & VA3 & VA4 & _).
    pose proof j_bounds as (S1 & S2 & S3 & S4 & S5). pose proof (total_arg_bytes_nonneg ENVP) as TE.
    change (2 ^ 47) with 140737488355328 in S3 |- *.
    assert (HW : forall p n, SB <= p -> 0 < n -> p + n <= SB + total_arg_bytes ARGV -> Callee6a.asan_win m p n)
      by (intros p n Q1 Q2 Q3; apply j_win_stack; lia).
    pose proof (str_ptrs_01 SB ARGV ltac:(lia)) as (P0 & P1).
    rewrite Forall_forall in VA4.
    split.
    - assert (N0 : nth_error ARGV 0 = Some (nth 0 ARGV [])) by (apply nth_error_nth'; lia).
      destruct (j_argv_bytes 0 _ N0) as (off & Hp & Ho & Ht & HB). rewrite P0 in Hp. injection Hp as Eo.
      assert (off = 0) by lia. subst off. rewrite Z.add_0_r in HB.
      exists SB. split; [exact j_cell0|].
      unfold A_mainStmt.astr_okA. split; [apply VA4; apply nth_In; lia|].
      split; [exact HB|]. split; [apply j_shz_stack; lia|]. split; [lia|]. split; [lia|].
      split; [eapply proj1, HR; lia|]. split; [eapply proj2, HR; lia|]. split; [apply HW; lia|].
      apply j_slack; [lia| exact RS].
    - intros HL. assert (N1 : nth_error ARGV 1 = Some (nth 1 ARGV [])) by (apply nth_error_nth'; lia).
      destruct (j_argv_bytes 1 _ N1) as (off & Hp & Ho & Ht & HB). rewrite (P1 ltac:(lia)) in Hp. injection Hp as Eo.
      exists (SB + Z.of_nat (length (nth 0 ARGV [])) + 1). split; [exact (j_cell1 HL)|].
      assert (off = Z.of_nat (length (nth 0 ARGV [])) + 1) by lia. subst off.
      replace (SB + (Z.of_nat (length (nth 0 ARGV [])) + 1))
        with (SB + Z.of_nat (length (nth 0 ARGV [])) + 1) in HB by ring.
      unfold A_mainStmt.astr_okA. split; [apply VA4; apply nth_In; lia|].
      split; [exact HB|]. split; [apply j_shz_stack; lia|]. split; [lia|]. split; [lia|].
      split; [eapply proj1, HR; lia|]. split; [eapply proj2, HR; lia|]. split; [apply HW; lia|].
      apply j_slack; [lia| exact RS].
  Qed.
End JSTACK.

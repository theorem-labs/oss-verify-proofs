(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtPlainAngW (unit-d,           ;           s1). NEW.
    The angelic plain law's per-event WITNESSES (RtPlainAng's EVW): for each event mallocng's tree issues, one lps
    answer that is an nstep answer AND granted, built from lps's own receptive witness (Checks/Progress) where that
    witness is a grant, or by hand through the event's spec otherwise.
    W1 (this part): brk(0), the query. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import Progress ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Prelude.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Mm Require Import Mmap.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Mm Require Import Mmap.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Placement.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog ubsan_halts.Spec.Malloc
  ubsan_halts.Spec.KInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim
  UbsanAgrees.ZL2.RtPairA.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Module LMmW := LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Module LPlW := LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.
Local Open Scope Z_scope.

(** ** W1. brk(0) *)

Definition brk0_eff (mo : Model) : resp :=
  let r := vm_brk (m_vmmaps mo) in mkEffectU r [] (brk_zeros (Z_to_bv 64 0) r r) (brk_unmaps r r) [] [].
Definition brk0_mo (mo : Model) : Model := with_brk_next mo (Z_to_bv 64 0) (vm_brk (m_vmmaps mo)).

Lemma brk0_nstep : forall mo, nstep (NBrk 0) mo (brk0_eff mo) (brk0_mo mo) [].
Proof.
  intros mo. cbn [nstep node_input]. split; [reflexivity|]. split.
  - pose proof (receptive (pure_input 214 [Z_to_bv 64 0]) mo) as R.
    rewrite (syscall_witness_brk (pure_input 214 [Z_to_bv 64 0]) mo ltac:(vm_compute; reflexivity)) in R.
    exact R.
  - intros (_ & Hr & _). unfold refusal_b in Hr. cbn in Hr. discriminate Hr.
Qed.

Lemma brk0_eff_shape : forall mo, brk0_eff mo = mkEffectU (vm_brk (m_vmmaps mo)) [] [] [] [] [].
Proof.
  intros mo. unfold brk0_eff, brk_zeros, brk_unmaps, brk_page_range, brk_is_grow.
  change (w_is0 (Z_to_bv 64 0)) with true. cbn [negb andb]. rewrite Z.ltb_irrefl.
  destruct (0 <? bv_unsigned (vm_brk (m_vmmaps mo))); reflexivity.
Qed.

(** ** W2. a brk grow, granted to its request *)

Definition brkg_eff (mo : Model) (w : word) : resp :=
  mkEffectU w [] (brk_zeros w w (vm_brk (m_vmmaps mo))) (brk_unmaps w (vm_brk (m_vmmaps mo))) [] [].
Definition brkg_mo (mo : Model) (w : word) : Model := with_brk_next mo w w.

Lemma brk_r_ok_grow : forall mo (w : word), 0 < bv_unsigned w ->
  bv_unsigned (min_brk (m_vmmaps mo)) <= bv_unsigned w -> bv_unsigned (vm_brk (m_vmmaps mo)) <= bv_unsigned w ->
  brk_grow_ok mo w w = true -> brk_r_ok mo w w = true.
Proof.
  intros mo w Hw Hmin Hb Hg. unfold brk_r_ok. rewrite (w_is0_pos w Hw).
  replace (bv_unsigned w <? bv_unsigned (min_brk (m_vmmaps mo))) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (bv_unsigned w <? bv_unsigned (vm_brk (m_vmmaps mo))) with false by (symmetry; apply Z.ltb_ge; lia).
  cbn [orb]. rewrite (proj2 (bv_eqb_eq w w) eq_refl). cbn [orb andb]. exact Hg.
Qed.

Lemma brkg_nstep : forall mo req, 0 < req < 2 ^ 64 ->
  bv_unsigned (min_brk (m_vmmaps mo)) <= req -> bv_unsigned (vm_brk (m_vmmaps mo)) <= req ->
  brk_grow_ok mo (Z_to_bv 64 req) (Z_to_bv 64 req) = true ->
  nstep (NBrk req) mo (brkg_eff mo (Z_to_bv 64 req)) (brkg_mo mo (Z_to_bv 64 req)) [].
Proof.
  intros mo req Hr Hmin Hb Hg.
  assert (Ew : bv_unsigned (Z_to_bv 64 req) = req).
  { rewrite Z_to_bv_unsigned. apply bv_wrap_small. change (bv_modulus 64) with (2 ^ 64). lia. }
  assert (Hok : brk_r_ok mo (Z_to_bv 64 req) (Z_to_bv 64 req) = true)
    by (apply brk_r_ok_grow; [lia| lia| lia| exact Hg]).
  cbn [nstep node_input]. split; [reflexivity|]. split.
  - apply check_syscall_sound_ok.
    rewrite (check_syscall_brk (pure_input 214 [Z_to_bv 64 req]) _ mo ltac:(vm_compute; reflexivity)).
    change (in_arg (pure_input 214 [Z_to_bv 64 req]) 0) with (Z_to_bv 64 req).
    unfold check_brk, brkg_eff, brkg_mo. rewrite Hok.
    rewrite (proj2 (listNN_eqb_eq _ _) eq_refl), (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
  - intros (_ & Hrf & _). unfold refusal_b in Hrf.
    replace (bv_unsigned (in_sysno (pure_input 214 [Z_to_bv 64 req])) =? 214) with true in Hrf
      by (vm_compute; reflexivity).
    change (in_arg (pure_input 214 [Z_to_bv 64 req]) 0) with (Z_to_bv 64 req) in Hrf.
    unfold brkg_eff in Hrf. cbn [eff_ret] in Hrf. unfold brk_refusal_b in Hrf.
    apply andb_prop in Hrf as [H1 He]. apply andb_prop in H1 as [_ Hn]. rewrite He in Hn. discriminate Hn.
Qed.

(** ** W3. a fresh read-write map, granted at a chosen page [g] *)

Lemma u64_small : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small. change (bv_modulus 64) with (2 ^ 64). exact Hz. Qed.

(** an address below 2^63 is no errno *)
Lemma not_errno_ret : forall g e, 0 <= g < 2 ^ 63 -> 1 <= e <= 4095 -> bv_eqb (Z_to_bv 64 g) (errno_ret e) = false.
Proof.
  intros g e Hg He. destruct (bv_eqb (Z_to_bv 64 g) (errno_ret e)) eqn:E; [|reflexivity]. exfalso.
  apply bv_eqb_eq in E. apply (f_equal bv_unsigned) in E. unfold errno_ret in E.
  rewrite u64_small in E by lia. rewrite Z_to_bv_unsigned in E. unfold bv_wrap in E.
  change (bv_modulus 64) with (2 ^ 64) in E.
  rewrite Z.mod_opp_l_nz in E; [| lia| rewrite Z.mod_small by lia; lia]. rewrite Z.mod_small in E by lia. lia.
Qed.

Definition mmapf_eff (g nZ : Z) : resp := mkEffectU (Z_to_bv 64 g) [] [(Z_to_bv 64 g, Z_to_bv 64 nZ)] [] [] [].

Definition mmapf_mo (mo : Model) (g nZ : Z) : Model :=
  let h := m_vmmaps mo in
  with_vmmaps (mkVmMapsFull (vm_reserved h) ((Z_to_bv 64 g, Z_to_bv 64 nZ) :: vm_maps h) (vm_noaccess h)
                            (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)) mo.

(*         (        G3,           ), lps 7706: an anonymous grant answers exactly Linux's placement
   (Checks/Placement.linux_place_is, the NULL hint, the run's thp), so the fresh-map witnesses W3 / W3b take the
   placement as their LAST premise (forced by the model; the other premises are kept as they were). *)
Lemma placeW_null : forall kb h nZ, LMmW.place_declined_b kb h (Z_to_bv 64 0) nZ = false.
Proof.
  intros kb h nZ. unfold LMmW.place_declined_b.
  replace (LMmW.hint_address (Z_to_bv 64 0)) with 0 by (vm_compute; reflexivity). reflexivity.
Qed.

Lemma placeW_is : forall mo len g, 0 < len < 2 ^ 62 -> 0 <= g < 2 ^ 64 ->
  LMmW.linux_place (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (mmap_len len) g ->
  LPlW.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (mmap_len len) (Z_to_bv 64 g) = true.
Proof.
  intros mo len g Hlen Hg Hpl.
  assert (Hml0 : 0 < mmap_len len).
  { unfold mmap_len, page_round_up_Z, page_size.
    assert (1 <= (len + 4096 - 1) / 4096) by (apply Z.div_le_lower_bound; lia). lia. }
  assert (Hmal : mmap_len len mod page_size = 0).
  { unfold mmap_len, page_round_up_Z, page_size. apply Z.mod_mul. lia. }
  apply LPlW.linux_place_is_iff; [exact Hml0| exact Hmal|]. rewrite u64_small by lia. exact Hpl.
Qed.

Lemma mmapf_rw_nstep : forall mo len g, 0 < len < 2 ^ 62 -> g mod page_size = 0 -> 0 < g ->
  g + mmap_len len <= alloc_top (m_vmmaps mo) -> alloc_top (m_vmmaps mo) < 2 ^ 62 ->
  region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 g) (Z_to_bv 64 (mmap_len len)) = true ->
  vm_backing_used mo + mmap_len len <= vm_limit (m_vmmaps mo) ->
  LMmW.linux_place (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (mmap_len len) g ->
  nstep (NMmap 0 len Malloc.PROT_RW KInv.MAPF) mo (mmapf_eff g (mmap_len len)) (mmapf_mo mo g (mmap_len len)) [].
Proof.
  intros mo len g Hlen Hal Hg Htop Htop2 Hfree Hbud Hpl.
  assert (Hg64 : 0 <= g < 2 ^ 64).
  { assert (0 <= mmap_len len) by (unfold mmap_len, page_round_up_Z, page_size;
      assert (0 <= (len + 4096 - 1) / 4096) by (apply Z.div_pos; lia); lia). lia. }
  pose proof (placeW_is mo len g Hlen Hg64 Hpl) as A4.
  assert (Hml : mmap_len len < 2 ^ 63).
  { unfold mmap_len, page_round_up_Z, page_size.
    pose proof (Z.mul_div_le (len + 4096 - 1) 4096 ltac:(lia)). lia. }
  assert (Hml0 : 0 <= mmap_len len).
  { unfold mmap_len, page_round_up_Z, page_size.
    assert (0 <= (len + 4096 - 1) / 4096) by (apply Z.div_pos; lia). lia. }
  assert (El : bv_unsigned (Z_to_bv 64 len) = len) by (apply u64_small; lia).
  assert (Eg : bv_unsigned (Z_to_bv 64 g) = g) by (apply u64_small; lia).
  cbn [nstep node_input]. split; [reflexivity|]. split.
  - apply check_syscall_sound_ok.
    rewrite (check_syscall_mmap (pure_input 222 [Z_to_bv 64 0; Z_to_bv 64 len; Z_to_bv 64 Malloc.PROT_RW; Z_to_bv 64 KInv.MAPF;
               Z_to_bv 64 (-1); Z_to_bv 64 0]) _ mo ltac:(vm_compute; reflexivity)).
    cbn [in_arg in_args pure_input nth].
    unfold check_mmap.
    replace (mmap_off_aligned_b (Z_to_bv 64 0)) with true by (vm_compute; reflexivity).
    replace (mmap_anon_b (Z_to_bv 64 KInv.MAPF)) with true by (vm_compute; reflexivity).
    rewrite (w_is0_pos (Z_to_bv 64 len)) by lia.
    replace (mmap_modeled_b (Z_to_bv 64 Malloc.PROT_RW) (Z_to_bv 64 KInv.MAPF) (Z_to_bv 64 0)) with true
      by (vm_compute; reflexivity).
    cbn [negb]. unfold mmapf_eff.
    rewrite placeW_null. cbv iota beta zeta.
    replace (errno_ret_in mmap_errnos (Z_to_bv 64 g)) with false
      by (unfold errno_ret_in, mmap_errnos; cbn [existsb]; rewrite not_errno_ret by (unfold ENOMEM; lia);
          reflexivity).
    rewrite El. fold (mmap_len len).
    rewrite A4.
    replace (mmap_noreserve_backed_ok (Z_to_bv 64 KInv.MAPF) mo (mmap_len len)) with true
      by (unfold mmap_noreserve_backed_ok; replace (mmap_noreserve_b (Z_to_bv 64 KInv.MAPF)) with false
            by (vm_compute; reflexivity); symmetry; apply Z.leb_le; exact Hbud).
    rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). cbn [andb].
    unfold with_mmap_backing. replace (mmap_noreserve_b (Z_to_bv 64 KInv.MAPF)) with false by (vm_compute; reflexivity).
    reflexivity.
  - intros (_ & Hrf & _). unfold refusal_b in Hrf.
    replace (bv_unsigned (in_sysno (pure_input 222 [Z_to_bv 64 0; Z_to_bv 64 len; Z_to_bv 64 Malloc.PROT_RW; Z_to_bv 64 KInv.MAPF;
               Z_to_bv 64 (-1); Z_to_bv 64 0])) =? 214) with false in Hrf by (vm_compute; reflexivity).
    replace (injected_arm (bv_unsigned (in_sysno (pure_input 222 [Z_to_bv 64 0; Z_to_bv 64 len; Z_to_bv 64 Malloc.PROT_RW;
               Z_to_bv 64 KInv.MAPF; Z_to_bv 64 (-1); Z_to_bv 64 0])))) with (injected_arm 222) in Hrf
      by (vm_compute; reflexivity).
    unfold mmapf_eff in Hrf. cbn [eff_ret] in Hrf.
    destruct (injected_arm 222) as [a|] eqn:Ea; [|discriminate Hrf].
    apply existsb_exists in Hrf as (e & He & Hb).
    assert (Hes : 1 <= e <= 4095).
    { vm_compute in Ea. injection Ea as <-. cbn in He. repeat (destruct He as [He|He]; [subst e; lia|]). contradiction. }
    rewrite not_errno_ret in Hb by lia. discriminate Hb.
Qed.

(** a non-brk answer below 2^63 is no spurious refusal, when the arm's errnos are errnos *)
Lemma not_spurious_small : forall cfg no args mo (rsp : resp), no <> 214 -> 0 <= no < 2 ^ 64 ->
  bv_unsigned (eff_ret rsp) < 2 ^ 63 ->
  (forall a, injected_arm no = Some a -> Forall (fun e => 1 <= e <= 4095) (ia_errnos a)) ->
  ~ spurious_refusal_cfg cfg (pure_input no args) mo rsp.
Proof.
  intros cfg no args mo rsp Hno Hr Hret Hie (_ & Hrf & _). unfold refusal_b in Hrf.
  replace (bv_unsigned (in_sysno (pure_input no args))) with no in Hrf
    by (cbn [in_sysno pure_input]; symmetry; apply u64_small; lia).
  replace (no =? 214) with false in Hrf by (symmetry; apply Z.eqb_neq; exact Hno).
  destruct (injected_arm no) as [a|] eqn:Ea; [|discriminate Hrf].
  apply existsb_exists in Hrf as (e & He & Hb).
  pose proof (proj1 (Forall_forall _ _) (Hie a eq_refl) e He) as Hes. cbv beta in Hes.
  rewrite <- (Z_to_bv_bv_unsigned _ (eff_ret rsp)) in Hb.
  pose proof (bv_unsigned_in_range 64 (eff_ret rsp)) as R.
  rewrite not_errno_ret in Hb by lia. discriminate Hb.
Qed.

(** ** W3b. a fresh inaccessible map at [g] *)

Definition mmapn_eff (g nZ : Z) : resp := mkEffectU (Z_to_bv 64 g) [] [] [(Z_to_bv 64 g, Z_to_bv 64 nZ)] [] [].

Definition mmapn_mo (mo : Model) (g nZ : Z) : Model :=
  let h := m_vmmaps mo in
  with_vmmaps (mkVmMapsFull (vm_reserved h) ((Z_to_bv 64 g, Z_to_bv 64 nZ) :: vm_maps h)
                            ((Z_to_bv 64 g, Z_to_bv 64 nZ) :: vm_noaccess h)
                            (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)) mo.

Lemma mmapf_none_nstep : forall mo len g, 0 < len < 2 ^ 62 -> g mod page_size = 0 -> 0 < g ->
  g + mmap_len len <= alloc_top (m_vmmaps mo) -> alloc_top (m_vmmaps mo) < 2 ^ 62 ->
  region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 g) (Z_to_bv 64 (mmap_len len)) = true ->
  LMmW.linux_place (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (mmap_len len) g ->
  nstep (NMmap 0 len Malloc.PROT_NONE KInv.MAPF) mo (mmapn_eff g (mmap_len len)) (mmapn_mo mo g (mmap_len len)) [].
Proof.
  intros mo len g Hlen Hal Hg Htop Htop2 Hfree Hpl.
  assert (Hg64 : 0 <= g < 2 ^ 64).
  { assert (0 <= mmap_len len) by (unfold mmap_len, page_round_up_Z, page_size;
      assert (0 <= (len + 4096 - 1) / 4096) by (apply Z.div_pos; lia); lia). lia. }
  pose proof (placeW_is mo len g Hlen Hg64 Hpl) as A4.
  assert (Hml0 : 0 <= mmap_len len).
  { unfold mmap_len, page_round_up_Z, page_size.
    assert (0 <= (len + 4096 - 1) / 4096) by (apply Z.div_pos; lia). lia. }
  assert (El : bv_unsigned (Z_to_bv 64 len) = len) by (apply u64_small; lia).
  assert (Eg : bv_unsigned (Z_to_bv 64 g) = g) by (apply u64_small; lia).
  cbn [nstep node_input]. split; [reflexivity|]. split.
  - apply check_syscall_sound_ok.
    rewrite (check_syscall_mmap (pure_input 222 [Z_to_bv 64 0; Z_to_bv 64 len; Z_to_bv 64 Malloc.PROT_NONE;
               Z_to_bv 64 KInv.MAPF; Z_to_bv 64 (-1); Z_to_bv 64 0]) _ mo ltac:(vm_compute; reflexivity)).
    cbn [in_arg in_args pure_input nth].
    unfold check_mmap.
    replace (mmap_off_aligned_b (Z_to_bv 64 0)) with true by (vm_compute; reflexivity).
    replace (mmap_anon_b (Z_to_bv 64 KInv.MAPF)) with true by (vm_compute; reflexivity).
    rewrite (w_is0_pos (Z_to_bv 64 len)) by lia.
    replace (mmap_modeled_b (Z_to_bv 64 Malloc.PROT_NONE) (Z_to_bv 64 KInv.MAPF) (Z_to_bv 64 0)) with false
      by (vm_compute; reflexivity).
    replace (mmap_noaccess_b (Z_to_bv 64 Malloc.PROT_NONE) (Z_to_bv 64 KInv.MAPF) (Z_to_bv 64 0)) with true
      by (vm_compute; reflexivity).
    cbn [negb]. unfold mmapn_eff.
    rewrite placeW_null. cbv iota beta zeta.
    replace (errno_ret_in mmap_errnos (Z_to_bv 64 g)) with false
      by (unfold errno_ret_in, mmap_errnos; cbn [existsb]; rewrite not_errno_ret by (unfold ENOMEM; lia);
          reflexivity).
    rewrite El. fold (mmap_len len).
    rewrite A4. rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). cbn [andb].
    unfold with_mmap_backing. replace (mmap_noreserve_b (Z_to_bv 64 KInv.MAPF)) with false by (vm_compute; reflexivity).
    reflexivity.
  - apply not_spurious_small; [lia| lia| unfold mmapn_eff; cbn [eff_ret]; lia|].
    intros a Ea. vm_compute in Ea. injection Ea as <-. cbn. repeat constructor; lia.
Qed.

(** ** W4. musl's MAP_FIXED guard page at [A], inside a map that holds it *)

Definition fixg_eff (A : Z) : resp := mkEffectU (Z_to_bv 64 A) [] [] [(Z_to_bv 64 A, Z_to_bv 64 4096)] [] [].

Definition fixg_mo (mo : Model) (A : Z) : Model :=
  let h := m_vmmaps mo in
  with_mmap_replacement (Z_to_bv 64 KInv.MAPFX) (Z_to_bv 64 A) (Z_to_bv 64 4096)
    (with_vmmaps (mkVmMapsFull (vm_reserved h) (vm_maps h)
                    ((Z_to_bv 64 A, Z_to_bv 64 4096) :: maps_subtract (vm_noaccess h) A (A + 4096))
                    (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)) mo).

Lemma fixg_nstep : forall mo A, A mod page_size = 0 -> 0 < A ->
  A + 4096 <= alloc_top (m_vmmaps mo) -> alloc_top (m_vmmaps mo) < 2 ^ 62 ->
  region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 A) (Z_to_bv 64 4096) = true ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 A) (Z_to_bv 64 4096) = true ->
  nstep (NMmap A Malloc.PGSZ Malloc.PROT_NONE KInv.MAPFX) mo (fixg_eff A) (fixg_mo mo A) [].
Proof.
  intros mo A Hal HA Htop Htop2 Hfree Hcont.
  assert (EA : bv_unsigned (Z_to_bv 64 A) = A) by (apply u64_small; lia).
  cbn [nstep node_input]. split; [reflexivity|]. split.
  - apply check_syscall_sound_ok.
    rewrite (check_syscall_mmap (pure_input 222 [Z_to_bv 64 A; Z_to_bv 64 Malloc.PGSZ; Z_to_bv 64 Malloc.PROT_NONE;
               Z_to_bv 64 KInv.MAPFX; Z_to_bv 64 (-1); Z_to_bv 64 0]) _ mo ltac:(vm_compute; reflexivity)).
    cbn [in_arg in_args pure_input nth].
    unfold check_mmap.
    replace (mmap_off_aligned_b (Z_to_bv 64 0)) with true by (vm_compute; reflexivity).
    replace (mmap_anon_b (Z_to_bv 64 KInv.MAPFX)) with true by (vm_compute; reflexivity).
    replace (w_is0 (Z_to_bv 64 Malloc.PGSZ)) with false by (vm_compute; reflexivity).
    replace (mmap_modeled_b (Z_to_bv 64 Malloc.PROT_NONE) (Z_to_bv 64 KInv.MAPFX) (Z_to_bv 64 0)) with false
      by (vm_compute; reflexivity).
    replace (mmap_noaccess_b (Z_to_bv 64 Malloc.PROT_NONE) (Z_to_bv 64 KInv.MAPFX) (Z_to_bv 64 0)) with false
      by (vm_compute; reflexivity).
    replace (mmap_fixed_noaccess_b (Z_to_bv 64 Malloc.PROT_NONE) (Z_to_bv 64 KInv.MAPFX) (Z_to_bv 64 0)) with true
      by (vm_compute; reflexivity).
    replace (page_round_up_Z (bv_unsigned (Z_to_bv 64 Malloc.PGSZ))) with 4096 by (vm_compute; reflexivity).
    cbn [negb]. rewrite EA.
    replace (two_pow_64 <=? A + 4096) with false by (symmetry; apply Z.leb_gt; unfold two_pow_64; lia).
    replace (A + 4096 <=? alloc_top (m_vmmaps mo)) with true by (symmetry; apply Z.leb_le; exact Htop).
    replace (A mod page_size =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hal).
    replace (0 <? A) with true by (symmetry; apply Z.ltb_lt; exact HA).
    cbn [negb]. rewrite Hfree, Hcont. cbn [andb]. unfold fixg_eff.
    replace (errno_ret_in mmap_errnos (Z_to_bv 64 A)) with false
      by (unfold errno_ret_in, mmap_errnos; cbn [existsb]; rewrite not_errno_ret by (unfold ENOMEM; lia);
          reflexivity).
    rewrite (proj2 (bv_eqb_eq (Z_to_bv 64 A) (Z_to_bv 64 A)) eq_refl), (proj2 (listNN_eqb_eq _ _) eq_refl).
    cbn [andb]. reflexivity.
  - apply not_spurious_small; [lia| lia| unfold fixg_eff; cbn [eff_ret]; rewrite EA; lia|].
    intros a Ea. vm_compute in Ea. injection Ea as <-. cbn. repeat constructor; lia.
Qed.

(** ** W5. munmap of a map the model holds exactly (lps's own receptive witness) *)

Definition munm_eff (a nZ : Z) : resp := mkEffectU (Z_to_bv 64 0) [] [] [(Z_to_bv 64 a, Z_to_bv 64 nZ)] [] [].

(*         (        G3,           ), lps 7706: the model's munmap witness leaves the request as a hole in both
   ledgers (Sys/Mm/Mmap.mmap_fixed_destroyed_next: maps_subtract over vm_maps too, no longer map_remove), so the
   witness's next model is written as the model writes it (Definition changed, forced by the model). *)
Definition munm_mo (mo : Model) (a nZ : Z) : Model :=
  with_mmap_destroyed (Z_to_bv 64 a) (Z_to_bv 64 nZ)
    (LMmW.mmap_fixed_destroyed_next (m_vmmaps mo) (Z_to_bv 64 a) (Z_to_bv 64 nZ)) mo.

Lemma munm_nstep : forall mo a len, a mod page_size = 0 -> 0 < a < 2 ^ 62 -> 0 < len < 2 ^ 62 ->
  a + mmap_len len <= TASK_SIZE ->
  map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len)) = true ->
  nstep (NMunmap a len) mo (munm_eff a (mmap_len len)) (munm_mo mo a (mmap_len len)) [].
Proof.
  intros mo a len Hal Ha Hlen Htop Hhas.
  assert (EA : bv_unsigned (Z_to_bv 64 a) = a) by (apply u64_small; lia).
  assert (El : bv_unsigned (Z_to_bv 64 len) = len) by (apply u64_small; lia).
  cbn [nstep node_input]. split; [reflexivity|]. split.
  - pose proof (receptive (pure_input 215 [Z_to_bv 64 a; Z_to_bv 64 len]) mo) as R.
    rewrite (syscall_witness_munmap (pure_input 215 [Z_to_bv 64 a; Z_to_bv 64 len]) mo
               ltac:(vm_compute; reflexivity)) in R.
    cbn [in_arg in_args pure_input nth] in R. unfold munmap_witness in R.
    rewrite EA, El in R. fold (mmap_len len) in R.
    replace (a mod page_size =? 0) with true in R by (symmetry; apply Z.eqb_eq; exact Hal).
    rewrite (w_is0_pos (Z_to_bv 64 len)) in R by lia. cbn [negb orb] in R.
    replace (TASK_SIZE <? a + mmap_len len) with false in R by (symmetry; apply Z.ltb_ge; lia).
    rewrite Hhas in R. unfold munm_mo, munm_eff. exact R.
  - apply not_spurious_small; [lia| lia| unfold munm_eff; cbn [eff_ret]; vm_compute; reflexivity|].
    intros a0 Ea. vm_compute in Ea. first [discriminate Ea| injection Ea as <-; cbn; repeat constructor; lia].
Qed.

(** ** W6. mprotect read-write of an inaccessible page inside a held map *)

Definition mprw_eff (A : Z) : resp := mkEffectU (Z_to_bv 64 0) [] [(Z_to_bv 64 A, Z_to_bv 64 4096)] [] [] [].

Lemma mprw_nstep : forall mo A, A mod page_size = 0 -> 0 < A < 2 ^ 62 ->
  map_contains (vm_noaccess (m_vmmaps mo)) (Z_to_bv 64 A) (Z_to_bv 64 4096) = true ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 A) (Z_to_bv 64 4096) = true ->
  mprotect_budget_ok mo (Z_to_bv 64 A) (Z_to_bv 64 4096) = true ->
  (*         (        G3,           ), lps 7706: the model answers CheckUnmodeled unless the page misses the vDSO
     pair (as the model's Common/RefNodes mprotect form): the one premise this lemma gains *)
  region_free (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (Z_to_bv 64 A) (Z_to_bv 64 4096) = true ->
  nstep (NMprotect A Malloc.PGSZ Malloc.PROT_RW) mo (mprw_eff A)
        (mprotect_model_next mo (Z_to_bv 64 A) (Z_to_bv 64 4096)) [].
Proof.
  intros mo A Hal HA Hna Hm Hbud Hvd.
  assert (EA : bv_unsigned (Z_to_bv 64 A) = A) by (apply u64_small; lia).
  cbn [nstep node_input]. split; [reflexivity|]. split.
  - apply check_syscall_sound_ok.
    rewrite (check_syscall_mprotect (pure_input 226 [Z_to_bv 64 A; Z_to_bv 64 Malloc.PGSZ;
               Z_to_bv 64 Malloc.PROT_RW]) _ mo ltac:(vm_compute; reflexivity)).
    cbn [in_arg in_args pure_input nth].
    unfold check_mprotect.
    replace (mprotect_grows_conflict_b (Z_to_bv 64 Malloc.PROT_RW)) with false by (vm_compute; reflexivity).
    rewrite EA. replace (A mod page_size =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hal).
    replace (w_is0 (Z_to_bv 64 Malloc.PGSZ)) with false by (vm_compute; reflexivity).
    replace (page_round_up_Z (bv_unsigned (Z_to_bv 64 Malloc.PGSZ))) with 4096 by (vm_compute; reflexivity).
    replace (two_pow_64 <=? A + 4096) with false by (symmetry; apply Z.leb_gt; unfold two_pow_64; lia).
    replace (mprotect_modeled_b (Z_to_bv 64 Malloc.PROT_RW)) with true by (vm_compute; reflexivity).
    cbn [negb]. rewrite Hna, Hm. cbn [andb]. unfold mprw_eff.
    replace (errno_ret_in mprotect_errnos (Z_to_bv 64 0)) with false by (vm_compute; reflexivity).
    rewrite Hbud. replace (w_is0 (Z_to_bv 64 0)) with true by (vm_compute; reflexivity).
    rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). rewrite Hvd. reflexivity.
  - apply not_spurious_small; [lia| lia| unfold mprw_eff; cbn [eff_ret]; vm_compute; reflexivity|].
    intros a0 Ea. vm_compute in Ea. first [discriminate Ea| injection Ea as <-; cbn; repeat constructor; lia].
Qed.

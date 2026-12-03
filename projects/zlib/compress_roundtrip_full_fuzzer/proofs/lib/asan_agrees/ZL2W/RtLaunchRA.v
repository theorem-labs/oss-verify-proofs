(** * ZL2W.RtLaunchRA — the driver's open premise [RtWireTop.LC_RT_prop] derived from the launch clauses of lps
                                          " "                                                                      
      component; no link of the image resolves, after following, to a device entry.

    Each clause is a hypothesis of [LC_RT_of_clauses], stated in this file's words over the image ([in_fs inp]) and
    the working folder ([in_cwd inp]); the comment above each names the Run definition and the read-back lemma it
    stands for ([RtHalts14C.lc4] proves all four from [valid_input]).  The rest comes from [valid_input]: the image
    is well formed and the working folder is a folder outside /proc and /sys ([valid_image]), every device entry
    sits under /dev ([Run.devices_in_dev_subtreeb]), and argv[1] has no separator, no NUL byte and is not ".."
    ([valid_argv]).  The driver opens argv[1] with no flags, so a final link is followed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prog.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Namei.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.RelSpecF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWireModel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWireTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLinkDev.
Import ListNotations.

Module WM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWireModel.
Module WT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtWireTop.
Module RSF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.RelSpecF.
Module LD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLinkDev.

(** the driver's open: [open(argv[1], O_RDONLY)] *)
Local Notation omd := (RSF.oword_md 0).

(** it walks as an open without O_NOFOLLOW and without O_DIRECTORY *)
Lemma omd_full : omd = WalkFull true false.
Proof. vm_compute. reflexivity. Qed.

(** a resolution with neither of the two results the walk gives outside the model or for a parent *)
Definition rgood (r : Resolved) : Prop := match r with ROutside | RParent _ _ => False | _ => True end.

(** components none of which is "proc" or "sys" *)
Definition cs_good (cs : list path) : Prop :=
  forall c, In c cs -> path_eqb c proc_comp = false /\ path_eqb c sys_comp = false.

(** ** The launch clauses *)

(** LC-cwd: [Run.cwd_off_rootb (in_cwd inp) = true], read back by [Run.valid_image_cwd_off_root] and
    [Run.valid_image_cwd_not_root]: the working folder is not "/" *)
Definition lc_cwd_off_root (C : path) : Prop := path_eqb C root = false.

(** LC-devcwd: [Run.cwd_off_devb (in_cwd inp) = true], read back by [Run.valid_image_cwd_off_dev]: the working folder
    is not /dev and not under /dev *)
Definition lc_cwd_off_dev (C : path) : Prop := in_dev_subtree C = false.

(** LC-procsys: [Run.links_off_proc_sysb] with [Run.link_body_off_proc_sysb], read back by
    [Run.valid_image_links_off_proc_sys]: no link body of the image has a proc or sys component *)
Definition lc_links_off_proc_sys (F : Fs) : Prop :=
  forall k b, fs_lookup F k = Some (ELink b) -> cs_good (path_split (link_text b)).

(** LC-devlink: [Run.links_off_devicesb] itself (with [Run.link_off_devicesb] and [Run.link_body_off_dotdotb]),
    read back by [Run.valid_image_links_off_devices]: no link body has a ".." component, and the walk of every link
    key from the root, as an open without O_NOFOLLOW walks it, ends at no device and at no folder of /dev.
    [RtLinkDev.link_follow_dev] reads it at a link one name below the working folder. *)
Definition lc_links_off_devices (F : Fs) : Prop := Run.links_off_devicesb F = true.

(** ** Walks off "proc" and "sys" never leave the model and never stop at a parent *)

Lemma cs_good_app : forall a b, cs_good a -> cs_good b -> cs_good (a ++ b).
Proof. intros a b Ha Hb c Hc. apply in_app_or in Hc as [Hc|Hc]; [exact (Ha c Hc)| exact (Hb c Hc)]. Qed.

Section Walk.
Variable F : Fs.
Variable md : WalkMode.
Hypothesis MP : mode_parent md = false.
Hypothesis MC : mode_create md = false.
Hypothesis LPS : lc_links_off_proc_sys F.

Lemma wc_good : forall fd next,
  (forall go, next = Some go -> forall f d k e cs lk ts lg, cs_good cs -> rgood (wr_res (go f d k e cs lk ts lg))) ->
  forall cs f d k e lk ts lg, cs_good cs -> rgood (wr_res (walk_comps F md fd next f d k e cs lk ts lg)).
Proof.
  intros fd next HN cs. induction cs as [|c r IH]; intros f d k e lk ts lg HG.
  - cbn [walk_comps]. rewrite MP. destruct e; try destruct d; exact I.
  - assert (Hc : path_eqb c proc_comp = false /\ path_eqb c sys_comp = false) by (apply HG; left; reflexivity).
    assert (HGr : cs_good r) by (intros c' Hc'; apply HG; right; exact Hc').
    destruct Hc as [Hp Hs].
    cbn [walk_comps].
    destruct (comp_nonempty c); cbn [negb]; [|apply IH; exact HGr].
    destruct e; try exact I.
    rewrite MP. cbn [andb].
    destruct (comp_kind c);
      try (apply IH; exact HGr);
      try (destruct (fs_lookup F (path_parent k)); [apply IH; exact HGr| exact I]).
    all: unfold at_outside; rewrite Hp, Hs; cbn [orb]; rewrite Bool.andb_false_r, MC; cbn [andb].
    all: destruct (fs_lookup F (child_key k c)) as [[i| |dv|b]|] eqn:L;
           try (apply IH; exact HGr); try (destruct (comps_done r); exact I).
    all: destruct (negb (comps_done r) || (f || last_slash r)); [|apply IH; exact HGr].
    all: destruct next as [go|]; [|exact I].
    all: destruct (fs_lookup F (link_start k b)) as [e0|]; [|exact I].
    all: apply (HN go eq_refl); apply cs_good_app; [exact (LPS _ _ L)| exact HGr].
Qed.

Lemma walk_good : forall n f d k e cs lk ts fd lg, cs_good cs -> rgood (wr_res (walk F md n f d k e cs lk ts fd lg)).
Proof using F md MP MC LPS.
  induction n as [|n IH]; intros f d k e cs lk ts fd lg HG; cbn [walk].
  - apply (wc_good fd None); [intros go Hgo; discriminate Hgo| exact HG].
  - apply wc_good; [|exact HG].
    intros go Hgo f' d' k' e' cs' lk' ts' lg' HG'. injection Hgo as <-. apply IH. exact HG'.
Qed.
End Walk.

(** ** A child of a folder off "/" and off /dev is off /dev *)

Lemma inits_snoc : forall {A} (l : list A) (x : A), inits (l ++ [x]) = inits l ++ [l ++ [x]].
Proof.
  induction l as [|y l IH]; intros x; cbn [app inits]; [reflexivity|].
  rewrite IH, map_app. reflexivity.
Qed.

Lemma child_off_dev : forall C c, canonical_key C = true -> comp_ok c = true ->
  path_eqb C root = false -> in_dev_subtree C = false -> in_dev_subtree (child_key C c) = false.
Proof.
  intros C c HC Hc HR HD.
  assert (KC : Forall (fun c0 => comp_ok c0 = true) (key_comps C ++ [c]))
    by (apply Forall_app; split; [now apply key_comps_ok | now constructor]).
  unfold in_dev_subtree, key_chain, child_key. rewrite key_comps_of_comps by exact KC.
  rewrite inits_snoc, map_app, existsb_app.
  unfold in_dev_subtree, key_chain in HD. rewrite HD. cbn [orb map existsb].
  destruct (path_eqb dev_dir (key_of_comps (key_comps C ++ [c]))) eqn:E; [|reflexivity].
  exfalso. apply path_eqb_eq in E.
  assert (E2 : key_comps dev_dir = key_comps C ++ [c]) by (rewrite E; apply key_comps_of_comps; exact KC).
  destruct (key_comps C) as [|c0 cs] eqn:KCC.
  - rewrite <- (key_of_comps_comps C HC), KCC in HR. cbn in HR. discriminate HR.
  - change (key_comps dev_dir) with [skipn 1 dev_dir] in E2.
    destruct cs; cbn in E2; discriminate E2.
Qed.

(** ** RA-OPEN *)

(** one unit of the follow budget: the walk over the pieces, with the next follow one unit lower *)
Lemma walk_S : forall F md n f d k e cs lk ts fd lg,
  walk F md (S n) f d k e cs lk ts fd lg =
  walk_comps F md fd (Some (fun f d k e cs lk ts lg => walk F md n f d k e cs lk ts (S fd) lg)) f d k e cs lk ts lg.
Proof. reflexivity. Qed.

(** argv[1], a name with no separator, no NUL byte, not "..": its resolution from a folder off "/" and off /dev is
    safe for the open *)
Lemma ores_safe_plain : forall F C p,
  wf_fs F -> fs_lookup F C = Some EDir -> canonical_key C = true -> Run.outside_proc_sysb C = true ->
  lc_cwd_off_root C -> lc_cwd_off_dev C -> Run.devices_in_dev_subtree F ->
  lc_links_off_proc_sys F -> lc_links_off_devices F ->
  p <> [] -> Namei.path_has_slash p = false -> ~ In (Z_to_bv 8 0) p -> path_eqb p Namei.dotdot_path = false ->
  ores_safe (wr_res (resolve_res omd F C p)).
Proof.
  intros F C p WF HC HCK OPS LR LD DEV LPS LDV Hne Hsl Hnul Hdd.
  assert (MP : mode_parent omd = false) by reflexivity.
  assert (MC : mode_create omd = false) by reflexivity.
  assert (MF : mode_follow omd = true) by reflexivity.
  assert (MD : mode_dir omd = false) by reflexivity.
  assert (ABS : path_absolute p = false).
  { unfold path_absolute. destruct p as [|b0 r]; [reflexivity|].
    unfold Namei.path_has_slash in Hsl. cbn [existsb] in Hsl. apply Bool.orb_false_iff in Hsl as [Hb _].
    exact Hb. }
  unfold resolve_res, resolve_start. rewrite ABS. unfold walk_from. rewrite HC.
  change link_max with (S 39). rewrite walk_S. rewrite MF, MD.
  destruct (path_eqb p dot_comp) eqn:Hdot.
  - (* "." : the working folder itself *)
    apply path_eqb_eq in Hdot. subst p. cbn. exact I.
  - assert (OK : comp_ok p = true).
    { assert (NE : comp_nonempty p = true) by (destruct p; [contradiction| reflexivity]).
      assert (DD : path_eqb p dotdot_comp = false) by exact Hdd.
      assert (SL : existsb (fun b => bv_eqb b path_slash_byte) p = false) by exact Hsl.
      assert (NN : existsb (fun b => bv_eqb b path_nul_byte) p = false).
      { destruct (existsb (fun b => bv_eqb b path_nul_byte) p) eqn:E; [|reflexivity]. exfalso.
        apply existsb_exists in E as (b & Hb & Eb). unfold bv_eqb in Eb. apply Z.eqb_eq in Eb. apply bv_eq in Eb.
        rewrite Eb in Hb. exact (Hnul Hb). }
      unfold comp_ok. rewrite NE, Hdot, DD, SL, NN. reflexivity. }
    rewrite (path_split_plain p OK).
    cbn [walk_comps]. rewrite (comp_ok_nonempty p OK). cbn [negb]. rewrite MP. cbn [andb].
    unfold comp_kind. rewrite (comp_ok_not_dot p OK), (comp_ok_not_dotdot p OK).
    unfold at_outside. rewrite LR. cbn [andb]. rewrite MC. cbn [andb].
    destruct (fs_lookup F (child_key C p)) as [[i| |dv|b]|] eqn:L;
      cbn [walk_comps comps_done forallb negb orb andb last_slash comps_trailing upd_kind upd_slash wr_res]; try exact I.
    + (* a device: under /dev, and the child of C is not *)
      pose proof (DEV _ _ L) as HDV.
      rewrite (child_off_dev C p HCK OK LR LD) in HDV. discriminate HDV.
    + (* a link, followed: never outside, never a parent (the walk lemma), never a device (LC-devlink) *)
      destruct (fs_lookup F (link_start C b)) as [e0|] eqn:L0; [|exact I].
      cbn [comps_done forallb negb orb andb].
      rewrite app_nil_r.
      pose proof (LD.link_follow_dev F omd C p b e0 omd_full WF HCK HC LR OPS OK L L0
                    (proj2 (Run.links_off_devicesb_at F (child_key C p) b LDV L))) as WD0.
      unfold ores_safe.
      match goal with |- context [wr_res (walk F omd ?n ?f ?d (link_start C b) e0 (path_split (link_text b)) ?lk ?ts
                                                ?fd ?lg)] =>
        pose proof (walk_good F omd MP MC LPS n f d (link_start C b) e0 (path_split (link_text b)) lk ts fd lg
                      (LPS _ _ L)) as WG;
        pose proof (fun kk dv => WD0 n f d eq_refl eq_refl eq_refl lk ts fd lg kk dv) as WD;
        revert WG WD;
        destruct (wr_res (walk F omd n f d (link_start C b) e0 (path_split (link_text b)) lk ts fd lg))
          as [kk [i| |dv|bb]| | | | | |]
      end; intros WG WD; cbn in WG; try exact I; try contradiction.
      exact (WD kk dv eq_refl).
Qed.

Lemma map_bytes_unsigned : forall a : list byte, map (Z_to_bv 8) (map bv_unsigned a) = a.
Proof. induction a as [|b a IH]; cbn [map]; [reflexivity| rewrite IH, Z_to_bv_bv_unsigned; reflexivity]. Qed.

(** RA-OPEN from the four launch clauses: [RtWireTop.LC_RT_prop] *)
Theorem LC_RT_of_clauses :
  (forall inp, valid_input inp -> lc_cwd_off_root (in_cwd inp)) ->
  (forall inp, valid_input inp -> lc_cwd_off_dev (in_cwd inp)) ->
  (forall inp, valid_input inp -> lc_links_off_proc_sys (in_fs inp)) ->
  (forall inp, valid_input inp -> lc_links_off_devices (in_fs inp)) ->
  WT.LC_RT_prop.
Proof.
  intros H1 H2 H3 H4 inp VI Hne Hlen.
  pose proof VI as (VARGV & _ & VIMG & _).
  pose proof VIMG as (HWF & HCK & HC & HDEV & _ & _ & _ & HOPS & _).
  pose proof VARGV as (_ & _ & _ & HNUL & HTL).
  assert (EA : map (Z_to_bv 8) (nth 1 (argv_Z (in_argv inp)) []) = nth 1 (in_argv inp) []).
  { unfold argv_Z. change (@nil Z) with (map bv_unsigned (@nil byte)). rewrite map_nth. apply map_bytes_unsigned. }
  rewrite EA in Hne. unfold WM.in_res. rewrite EA.
  destruct (in_argv inp) as [|a0 [|a1 r]] eqn:AV; cbn [nth] in *; [contradiction| contradiction|].
  cbn [tl] in HTL. inversion HTL as [|x l [Hsl Hdd] _]; subst.
  inversion HNUL as [|x0 l0 _ HNUL1]; subst. inversion HNUL1 as [|x1 l1 Hn1 _]; subst.
  apply ores_safe_plain; try assumption.
  - exact (H1 inp VI).
  - exact (H2 inp VI).
  - exact (Run.devices_in_dev_subtreeb_sound _ HDEV).
  - exact (H3 inp VI).
  - exact (H4 inp VI).
Qed.

(**         (          ,           R7): RA-OPEN with no premise.  The four launch clauses hold of every valid input:
    each is read back from [valid_input] by [Run.valid_image]'s lemmas (the plain row's [RtHalts14C.lc4], word for
    word), and [LC_RT_of_clauses] turns them into [RtWireTop.LC_RT_prop].  The ASan round trip's row tops
    (W5D/A5EndA, ZL2W/RtPlainRow) discharge the premise with it. *)
Theorem LC_RT_valid : WT.LC_RT_prop.
Proof.
  apply LC_RT_of_clauses; intros inp VI; pose proof VI as (_ & _ & VIMG & _).
  - pose proof (Run.valid_image_cwd_off_root inp VIMG) as H. unfold Run.cwd_off_rootb in H.
    unfold lc_cwd_off_root. apply negb_true_iff in H. exact H.
  - pose proof (Run.valid_image_cwd_off_dev inp VIMG) as H. unfold Run.cwd_off_devb in H.
    unfold lc_cwd_off_dev. apply negb_true_iff in H. exact H.
  - pose proof (Run.valid_image_links_off_proc_sys inp VIMG) as H.
    intros k b L c Hc. pose proof (Run.links_off_proc_sysb_at _ k b H L) as HB.
    unfold Run.link_body_off_proc_sysb in HB. rewrite forallb_forall in HB.
    specialize (HB c Hc). cbv beta in HB. apply negb_true_iff, orb_false_iff in HB. exact HB.
  - exact (Run.valid_image_links_off_devices inp VIMG).
Qed.

(* SPDX-License-Identifier: MIT *)
(* the stitching over GzBW/PGzcompWB's B walks: its register notations
   ([dregs], [bregs], [pregs], new [pregsD] for the direct test before flush is loaded) and [gc_frL] restated over B's
   registers and frame slots; the frames carry flush (wz flush) and the state at 104 / 112; the walk calls follow the
   walks' new premises (the frame at gc_w3c / gc_w12l / gc_w12d) and posts (lc2, l120, a2'). No statement changed. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes RzCPS ImageA Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require GzStale.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB WalkB KitB RtCalleesB GzLibContractsB GzLookKitB ArtKeep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB GzWriteCallsB GzDeflCallsB GzCompKitB PGzinitWB PGzcompWB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variables (pc_of stack_of : gz_fn -> Z).
Variables (cpc_of cstack_of : gz_callee -> Z) (cfk_of : gz_callee -> nat).
Hypothesis Hpc : pc_of FGz_comp = GZC.
Hypothesis Hpci : pc_of FGz_init = GZI.
Hypothesis Hcpcw : cpc_of CWrite = GZC_WR.
Hypothesis Hcpcd : cpc_of CDeflate = GZC_DFP.
Hypothesis Hcpcr : cpc_of CDeflateReset = GZC_DRP.
Hypothesis Hstk : 256 + RT_STACK <= stack_of FGz_comp /\ 256 + stack_of FGz_init <= stack_of FGz_comp
                  /\ 256 + cstack_of CWrite <= stack_of FGz_comp /\ 256 + cstack_of CDeflate <= stack_of FGz_comp
                  /\ 256 + cstack_of CDeflateReset <= stack_of FGz_comp.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Hypothesis Hzrd_weak : zrd_weak_law zrd.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** The credit (GzCreditA's [C], [K], [phi], [PHI0]; GzDeflCallsB's [psi], [KR], [KP], [CRD]). *)
Variables (C K : Z) (phi : DS -> Z) (psi : DS -> Z -> Z -> Z) (KR KP PHI0 CRD : Z).
Hypothesis HC : 0 <= C.
Hypothesis HK : 0 <= K.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.
Hypothesis Hpsi_lo : forall d n f, C * phi d <= psi d n f.
Hypothesis Hpsi_hi : forall d n f, psi d n f <= C * phi d + KP.
Hypothesis HKPR : 0 <= KR /\ 0 <= KP /\ KP + KR <= K.
(** The callees. *)
Hypothesis WRA : write_ok_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of wr_ok.
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis Hheap : law_heap_below addr env.
Hypothesis Halign : law_owned_align addr env.
Hypothesis DEFLA : deflate_cspecA gops addr zrd d_tin d_tout dblocks env frame cl_live cl_frames RT nstep cpc_of cstack_of
                     cfk_of C psi.
Hypothesis DRESA : dreset_cspecA gops addr zrd d_tin d_tout dblocks env frame cl_live cl_frames RT nstep cpc_of cstack_of
                     cfk_of C phi KR.
(** deflate's and deflateReset's fake frames fit in gz_comp's. *)
Hypothesis Hres : (cfk_of CDeflate <= fk_of FGz_comp)%nat /\ (cfk_of CDeflateReset <= fk_of FGz_comp)%nat.
(** gz_init (the size-0 entry): its statement, its frames and live chunks within gz_comp's. *)
Hypothesis INITA : gz_init_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                     cl_live cl_frames RT nstep fk_of cr_of lv_of phi PHI0.
Hypothesis Hres2 : (fk_of FGz_init <= fk_of FGz_comp)%nat /\ (lv_of FGz_init <= lv_of FGz_comp)%nat.
(** gz_comp stores 0 into errno before each write.  errno's cell is the
    client's memory: a call with no client
    writes keeps it, and gz_comp's own store there is a client write ([law_client_write] in [Hlaws]). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

(** errno's cell across a call with no client writes (PGzzeroB's errno_frame). *)
Lemma gc_errno_frame : forall c s s' m m' sp', frame c s s' m m' sp' [] -> errno_cellA m -> errno_cellA m'.
Proof.
  intros c s s' m m' sp' Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp' [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp') ltac:(lia) I).
Qed.

(** A live chunk misses errno's cell (PGzzeroB's errno_far). *)
Lemma gc_errno_far : forall (Σ0 : rts RT) (m : mem) (p n : Z), ART RT Σ0 m -> In (p, n) (rt_live RT Σ0) ->
  TP_A - 160 <= p \/ p + n <= TP_A - 164.
Proof.
  intros Σ0 m p n HA Hin. pose proof (af_live_range RT AF Σ0 m _ _ HA Hin) as (_ & _ & Hr).
  unfold SEGTOP_A, TP_A in *. lia.
Qed.

(** errno's cell across a walk's stores in one interval that misses it. *)
Lemma gc_errno_munch1 : forall (m m' : mem) (a b : Z), errno_cellA m -> munch [(a, b)] m m' -> wmono bsegs m m' ->
  b <= TP_A - 164 \/ TP_A - 160 <= a -> errno_cellA m'.
Proof.
  intros m m' a b He MU WM Hd. apply (errno_munch m m' _ He MU WM). cbn [disjoint_from].
  unfold TP_A in *. split; [lia| exact I].
Qed.

Lemma gc_errno_intro : forall (m : mem) (v : word), rw_cells bsegs m (TP_A - 164) [C4 v] -> errno_cellA m.
Proof. intros m v H. exists v. exact H. Qed.

(** zlib 1.4: [w_back] keeps [size_want], which gz_init's ASan statement does not state; the model's run
    gives it. *)
Lemma gc_implMA_path : forall {X : Type} (act : @M St X) (s0 : St) (Q : X -> St -> config -> Prop) (cf : config),
  implMA bsegs node nstep obsF act s0 Q cf ->
  implMA bsegs node nstep obsF act s0
    (fun a s' c' => (exists mo tr mo1, tpath nstep (act s0) mo tr (Exc.Ok (a, s')) mo1) /\ Q a s' c') cf.
Proof.
  intros X act s0 Q cf H Hu. eapply cps_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros c' (a & s' & mo1 & Hp & Ho & HQ). exists a, s', mo1. split; [exact Hp|]. split; [exact Ho|].
  split; [exists (cfg_model cf), [], mo1; exact Hp| exact HQ].
Qed.

Lemma gc_tpath_gbind_inv : forall {X Y : Type} (c : @M St X) (k : X -> @M St Y) (s0 : St) mo tr (r : Y * St) mo',
  tpath nstep (gbind gops c k s0) mo tr (Exc.Ok r) mo' ->
  exists tr1 (a : X) (s1 : St) mo1 tr2,
    tpath nstep (c s0) mo tr1 (Exc.Ok (a, s1)) mo1 /\ tpath nstep (k a s1) mo1 tr2 (Exc.Ok r) mo'.
Proof.
  intros X Y c k s0 mo tr r mo' H. rewrite gbind_mbind in H. unfold mbind in H.
  apply ITree.tpath_ebind in H. destruct H as [[_ E]|(tr1 & [a s1] & mo1 & tr2 & H1 & H2 & _)]; [discriminate E|].
  exists tr1, a, s1, mo1, tr2. split; [exact H1| exact H2].
Qed.

Lemma gc_tpath_gret_inv : forall {X : Type} (a : X) (s0 : St) mo tr (r : X * St) mo',
  tpath nstep (gret gops a s0) mo tr (Exc.Ok r) mo' -> r = (a, s0).
Proof.
  intros X a s0 mo tr r mo' H. rewrite gret_mret in H. unfold mret in H. cbn [tpath] in H.
  destruct H as (E & _ & _). injection E as E. symmetry. exact E.
Qed.

(** A run of gz_init that gives 0 leaves size = want (the model's [set_size (g_want _)]). *)
Lemma gc_init_want : forall (g : G) (s0 : St) mo tr (g' : G) (z : Z) (s' : St) mo1,
  tpath nstep (gz_init gops g s0) mo tr (Exc.Ok ((g', z), s')) mo1 -> z = 0 -> size_want g'.
Proof.
  intros g s0 mo tr g' z s' mo1 H Hz. unfold gz_init in H.
  destruct (g_direct g =? 0) eqn:Ed.
  all: repeat (cbn [set_in g_direct] in H; rewrite ?Ed in H; cbn [set_in g_direct] in H;
               apply gc_tpath_gbind_inv in H;
               let xx := fresh "xx" in destruct H as (? & xx & ? & ? & ? & _ & H);
               lazymatch type of xx with option _ => destruct xx | sum _ _ => destruct xx | _ => idtac end).
  all: cbn [set_in g_direct] in H; rewrite ?Ed in H; cbn [set_in g_direct] in H.
  all: try (apply gc_tpath_gret_inv in H; injection H as E1 E2 _; subst;
            first [ discriminate | lia | (unfold size_want; right; reflexivity) ]).
Qed.

(** A point inside intervals that all miss [E, E + n) is outside it. *)
Lemma gc_sep_outside : forall (K0 : list (Z * Z)) (E n x : Z), Forall (fun iv => E + n <= fst iv \/ snd iv <= E) K0 ->
  ~ outside K0 x -> ~ (E <= x < E + n).
Proof.
  induction K0 as [|[lo0 hi0] K0 IH]; intros E n x HF Hx.
  - exfalso. apply Hx. exact I.
  - inversion HF as [|? ? H1 H2]; subst. cbn [fst snd] in H1. cbn [outside] in Hx.
    destruct (Z_le_dec lo0 x) as [Hl|Hl]; [destruct (Z_lt_dec x hi0) as [Hh|Hh]|].
    + lia.
    + apply (IH E n x H2). intros Ho. apply Hx. split; [lia| exact Ho].
    + apply (IH E n x H2). intros Ho. apply Hx. split; [lia| exact Ho].
Qed.

(** A pure step of the model ([gd_deflate], [gd_reset]) answered by a call whose act returns it. *)
Lemma gc_pure : forall {X Y : Type} (v : X) (k : X -> @M St Y) s Q cf,
  implMA bsegs node nstep obsF (mbind (mret v) k) s Q cf -> implMA bsegs node nstep obsF (k v) s Q cf.
Proof. intros X Y v k s Q cf H. exact H. Qed.

Lemma gc_pure_r : forall {X Y : Type} (v : X) (k : X -> @M St Y) s Q cf,
  implMA bsegs node nstep obsF (k v) s Q cf -> implMA bsegs node nstep obsF (mbind (mret v) k) s Q cf.
Proof. intros X Y v k s Q cf H. exact H. Qed.

(** Outside the owned blocks above everything they cover. *)
Lemma gc_outside_above : forall (W : list (Z * Z)) x lo', Forall (fun iv => snd iv <= lo') W -> lo' <= x -> outside W x.
Proof.
  induction W as [|[a b] W IH]; intros x lo' HF Hx; cbn [outside]; [exact I|].
  apply Forall_cons_iff in HF as [H1 H2]. cbn [snd] in H1. split; [lia| exact (IH x lo' H2 Hx)].
Qed.

(** A range-classed buffer in the stack window ends 16 bytes below the stack top (gc_bs_mid's bound, for
    in_placeA's third case). *)
Lemma rng_top16 : forall Σ (m : mem) (B n : Z), ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= B -> 0 < n ->
  rng_class RT Σ B n -> B + n <= USTACK_TOP - 10.
Proof.
  intros Σ m B n HART Hsp Hn Hrng.
  pose proof (af_sp0_range RT AF Σ m HART) as S0.
  destruct Hrng as [(p & k & Hp & H1 & H2) | [(f & k & Hf & H1 & H2) | [Hs | (H1 & H2)]]].
  - pose proof (af_live_range RT AF Σ m p k HART Hp) as (_ & P1 & _). lia.
  - pose proof (af_frames_range RT AF Σ m f k HART Hf) as (_ & P1 & _). lia.
  - lia.
  - unfold SEGTOP_A, STACK_WIN in *. lia.
Qed.

(** A caller buffer at or above a frame's sp, and any part of it, after a stretch that keeps [rt_sp0] and [rt_vsh]
    (GzAW/KitAW's [bs_stack_sub], for a middle part). *)
Lemma gc_bs_mid : forall Σ0 Σ1 (m0 m1 : mem) (sp B n B' n' : Z), ART RT Σ0 m0 -> ART RT Σ1 m1 ->
  rt_sp0 RT Σ1 = rt_sp0 RT Σ0 -> rt_vsh RT Σ1 = rt_vsh RT Σ0 -> rt_sp0 RT Σ0 - STACK_WIN <= sp -> sp <= B -> 0 < n ->
  B <= B' -> 0 <= n' -> B' + n' <= B + n -> acc bsegs m0 B n -> rng_class RT Σ0 B n ->
  acc bsegs m1 B' n' /\ rng_class RT Σ1 B' n'.
Proof.
  intros Σ0 Σ1 m0 m1 sp B n B' n' HART HART' Esp0 Evsh Hsp HB Hn HB' Hn' Hle Hacc Hrng.
  pose proof (af_sp0_range RT AF Σ0 m0 HART) as S0.
  assert (Hst : rt_sp0 RT Σ0 - STACK_WIN + 64 <= B /\ B + n <= USTACK_TOP - 10).
  { destruct Hrng as [(p & k & Hp & H1 & H2) | [(f & k & Hf & H1 & H2) | [Hs | (H1 & H2)]]].
    - pose proof (af_live_range RT AF Σ0 m0 p k HART Hp) as (_ & P1 & _). lia.
    - pose proof (af_frames_range RT AF Σ0 m0 f k HART Hf) as (_ & P1 & _). lia.
    - exact Hs.
    - unfold SEGTOP_A, STACK_WIN in *. lia. }
  split.
  - pose proof (art_acc_stack_keep RT AF Σ0 Σ1 m0 m1 B n HART HART' Evsh Esp0 ltac:(lia) ltac:(lia) Hacc) as Hacc'.
    unfold acc in *. intros i Hi. specialize (Hacc' (B' - B + i) ltac:(lia)).
    replace (B + (B' - B + i)) with (B' + i) in Hacc' by lia. exact Hacc'.
  - right. right. left. rewrite Esp0. lia.
Qed.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_w := (GzContracts.res_w bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA bsegs node nstep obsF).
(* gz_comp is charged and refunded on the potential WITHOUT the
   pending seek ([gz_PhiN]); it never changes [skip]. *)
Local Notation Phi := (gz_PhiN C K phi).
(** GzCompKitB's lemmas at this section's parameters. *)
Local Notation gz_rel_keepA := (gz_rel_keep addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri).
Local Notation in_avail_lenA := (in_avail_len addr dblocks iblocks).
Local Notation avail_bytesA := (avail_bytes addr dblocks iblocks).
Local Notation write_place_inA := (write_place_in addr dblocks iblocks).
Local Notation rel_in_advanceA := (rel_in_advance addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri).
Local Notation owned_advanceA := (owned_advance dblocks iblocks).
Local Notation user_src_advanceA := (user_src_advance addr dblocks iblocks).

(** The pending input's range from next_in. *)
Lemma gc_ni_rng : forall m (gh : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr gh inp outp nxt start skip ni no how eof past rst ao -> gz_mem bsegs addr dblocks iblocks m gh inp outp ni ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks gh) -> g_size gh <> 0 ->
  0 < s_ain (g_strm gh) -> 0 < ni /\ ni + s_ain (g_strm gh) < 2 ^ 63.
Proof.
  intros m gh inp outp nxt start skip ni no how eof past rst ao Hf Hmem Hrng Hsz Ha.
  pose proof Hf as (Hfi & _ & _ & _ & _ & _ & Hfni & _). pose proof Hmem as (_ & _ & Huser & _ & _).
  specialize (Hfni ltac:(lia)). specialize (Huser ltac:(lia)).
  revert Hfni Huser. destruct (s_src (g_strm gh)) as [off|bs off] eqn:Esrc; intros Hfni Huser.
  - destruct Huser as [Ho Hob]. destruct (Hfi Hsz) as (p & Ep & Einp).
    assert (Hin : In (addr p, addr p + zlen (b_data (g_in gh))) (gz_fp addr dblocks iblocks gh)).
    { change (gz_fp addr dblocks iblocks gh) with (fp_of addr (owned (Some gh))).
      apply (in_fp addr _ (p, zlen (b_data (g_in gh)))). cbn [GzContracts.owned gz_allocs]. right.
      apply in_owned_in; [exact Hsz| exact Ep]. }
    rewrite Forall_forall in Hrng. pose proof (Hrng _ Hin) as H. cbn [fst snd] in H. lia.
  - destruct Huser as (ua' & Eni & _ & _ & Hua' & Hub' & Ho & Hob). lia.
Qed.

(** Taking pending input lowers the potential. *)
Lemma gc_Phi_adv : forall (gh : G) k, 0 <= k <= s_ain (g_strm gh) -> Phi (in_advance k gh) <= Phi gh.
Proof.
  intros gh k Hk. unfold gz_PhiN, gz_ind, gz_phi, in_advance.
  cbn [set_ain set_src set_strm g_strm s_ain s_z g_seek g_skip].
  destruct (Z.eqb_spec (s_ain (g_strm gh) - k) 0); destruct (Z.eqb_spec (s_ain (g_strm gh)) 0); nia.
Qed.

(** The handle relation at another flag function that agrees at the handle's [reset] (GzP/GzComp's
    [rel_fl_mono]). *)
Lemma gc_rel_fl : forall (fl1 fl2 : bool -> bool) m A0 (gh : G),
  gz_rel bsegs addr (fun r => zrd (fl1 r)) zri d_tin d_tout i_tin i_tout dblocks iblocks m A0 gh ->
  (forall S d, zrd (fl1 (gz_live gh)) m S d -> zrd (fl2 (gz_live gh)) m S d) ->
  gz_rel bsegs addr (fun r => zrd (fl2 r)) zri d_tin d_tout i_tin i_tout dblocks iblocks m A0 gh.
Proof.
  intros fl1 fl2 m A0 gh H Hf.
  destruct H as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                 p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hfields|]. split; [exact Hmem|].
  split; [| split; assumption].
  unfold gz_zstate in Hz |- *. destruct (s_z (g_strm gh)) as [|d|i]; [exact Hz| |exact Hz].
  destruct Hz as (Hzr & Eti & Eto). split; [exact (Hf _ _ Hzr)| split; assumption].
Qed.

(** A compressing handle's [out] fields in the head and the stream. *)
Lemma gc_out_fields : forall (gh : G) po nxt inp outp start skip ni no how eof past rst ao,
  gz_fields addr gh inp outp nxt start skip ni no how eof past rst ao -> comp_live gh -> b_ptr (g_out gh) = Some po ->
  outp = addr po /\ nxt = addr po + x_next (g_x gh) /\ no = addr po + s_nout (g_strm gh) /\ ao = s_aout (g_strm gh).
Proof.
  intros gh po nxt inp outp start skip ni no how eof past rst ao Hf Hcl Hpo.
  pose proof Hcl as (Hsz & Hmw & Hd0).
  destruct Hf as (_ & Hfo & Hfx & _ & _ & _ & _ & Hfcl & _).
  destruct (Hfo (conj Hsz (or_intror Hd0))) as (p & Ep & Eop). rewrite Hpo in Ep. injection Ep as <-.
  split; [exact Eop|]. split.
  - rewrite (Hfx (conj Hsz (or_intror Hd0))); [rewrite Eop; reflexivity|]. intros Hr. rewrite Hmw in Hr.
    unfold GZ_WRITE, GZ_READ in Hr. discriminate.
  - destruct (Hfcl Hcl) as [Eno Eao]. rewrite Eno, Eop. split; [reflexivity| exact Eao].
Qed.

(** deflate's stream home: the blocks are owned entries, and the stream lies in the handle's state block. *)
Lemma gc_dhome : forall (gh : G) d, s_z (g_strm gh) = ZDef d ->
  ivs_disjoint (gz_fp addr dblocks iblocks gh) -> addr (g_self gh) mod 8 = 0 ->
  dhome addr dblocks (owned (Some gh)) (addr (g_self gh) + GZ_OFF_STRM) d.
Proof.
  intros gh d Ez Hdisj HA8. unfold dhome.
  assert (Hsub : forall x, In x (dblocks d) -> In x (gz_owned dblocks iblocks gh)).
  { intros x Hx. unfold gz_owned. apply in_or_app. right. right. apply in_or_app. right. unfold z_allocs.
    rewrite Ez. exact Hx. }
  split.
  - intros x Hx. cbn [GzContracts.owned gz_allocs]. right. exact (Hsub x Hx).
  - exists (g_self gh), GZ_STATE_SIZE. split; [cbn [GzContracts.owned gz_allocs]; left; reflexivity|].
    split.
    + intros Hin. apply in_map_iff in Hin as ([p k] & E & Hp). cbn [fst snd] in E. injection E as E1 E2. subst k.
      unfold gz_fp, fp_of in Hdisj. cbn [gz_allocs map ivs_disjoint fst snd] in Hdisj. destruct Hdisj as [Hf _].
      rewrite Forall_forall in Hf.
      assert (Hin2 : In (addr p, addr p + GZ_STATE_SIZE)
                       (map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) (gz_owned dblocks iblocks gh))).
      { apply in_map_iff. exists (p, GZ_STATE_SIZE). split; [reflexivity| exact (Hsub _ Hp)]. }
      specialize (Hf _ Hin2). cbn [fst snd] in Hf. unfold GZ_STATE_SIZE in *. lia.
    + unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. split; [lia|]. split; [lia|]. split; [exact HA8|].
      split; [reflexivity|]. replace (addr (g_self gh) + 136) with (addr (g_self gh) + 17 * 8) by lia.
      rewrite Z_mod_plus_full. exact HA8.
Qed.

(** Bytes outside a walk's stores agree. *)
Lemma gc_agree_munch : forall (m m2 : mem) (a b B n : Z), munch [(a, b)] m m2 -> b <= B \/ B + n <= a ->
  agree_on m m2 B n.
Proof.
  intros m m2 a b B n MU Hd x Hx. first [symmetry; apply MU | apply MU]; cbn [outside]; split; [lia| exact I].
Qed.

(** Cells outside a walk's stores stay. *)
Lemma gc_cells_munch : forall (m m2 : mem) (a b B : Z) (cs : list cell), rw_cells bsegs m B cs ->
  munch [(a, b)] m m2 -> b <= B \/ B + Z.of_nat (cells_size cs) <= a -> rw_cells bsegs m2 B cs.
Proof.
  intros m m2 a b B cs H MU Hd. apply (rw_cells_agree_nw bsegs m m2 _ _ H). intros y Hy.
  first [symmetry; apply MU | apply MU]; cbn [outside]; split; [lia| exact I].
Qed.

(** zlib 1.4: [gz_ok] reads [again], so a store to it keeps [gz_ok] for an int value (GzP/GzComp's gz_ok_again). *)
Lemma gz_ok_again : forall (gh : G) v, gz_ok gh -> in_int v -> gz_ok (set_again v gh).
Proof.
  intros gh v H Hv. unfold gz_ok in *.
  cbn [set_again g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof
       g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm] in *.
  tauto.
Qed.

(** zlib 1.4: after [state->again = 0] (gz_comp's store at A + 76 before each write) the handle is
    [set_again 0 gh]: the head's again cell holds 0 (the walk's head with [pad0_ag 0], GzP/GzHead14), and nothing
    else of the handle moved (GzP/GzComp's rel_again, at [bsegs] and a flag function). *)
Lemma gc_rel_again : forall (fl : bool -> bool) (m m' : mem) (gh : G) nxt inp outp start skip ni no ti to how eof past
    rst ao pad0 pad1 p1 p2,
  rw_cells bsegs m (addr (g_self gh)) (head_cells addr gh nxt inp outp start skip how eof past rst pad0 pad1) ->
  rw_cells bsegs m' (addr (g_self gh))
    (gz_head (x_have (g_x gh)) nxt (x_pos (g_x gh)) (g_mode gh) (g_fd gh) (addr (fst (g_path gh))) (g_size gh)
             (g_want gh) inp outp (g_direct gh) how start eof past (g_level gh) (g_strategy gh) rst skip (g_seek gh)
             (g_err gh) (msg_addr addr gh) (pad0_ag 0 (pad0_14 gh pad0)) pad1) ->
  rw_cells bsegs m' (addr (g_self gh) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm gh)) ti no ao to p1 p2) ->
  gz_fields addr gh inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m gh inp outp ni ->
  gz_zstate bsegs (fun r => zrd (fl r)) zri d_tin d_tout i_tin i_tout m (addr (g_self gh) + GZ_OFF_STRM) gh ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks gh) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks gh) ->
  munch [(addr (g_self gh) + 76, addr (g_self gh) + 80)] m m' -> wmono bsegs m m' ->
  gz_rel bsegs addr (fun r => zrd (fl r)) zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self gh))
    (set_again 0 gh).
Proof.
  intros fl m m' gh nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hhead Hhead' Hzs' Hf Hmem Hz Hdisj Hrng Hmu Hwm.
  assert (L16 : (16 <= length pad0)%nat).
  { unfold head_cells in Hhead. eapply head_cells_pad0_len. exact Hhead. }
  rewrite (pad0_ag_14 gh pad0 0 L16) in Hhead'.
  apply (rel_hz addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri fl (addr (g_self gh) + 76)
           (addr (g_self gh) + 80) m m' gh (set_again 0 gh) nxt inp outp start skip ni no ti to how eof past rst ao
           nxt start skip no how eof past rst ao pad0 pad1 p1 p2); try reflexivity.
  - exact Hf.
  - exact Hmem.
  - exact Hz.
  - exact Hdisj.
  - exact Hrng.
  - exact Hmu.
  - exact Hwm.
  - lia.
  - lia.
  - exact Hhead'.
  - exact Hzs'.
  - exact Hf.
Qed.

(** gz_comp's result relation for the entry handle [g] in state block [file]: [gz_comp_stmtA]'s and
    [gz_comp_stmt2A]'s conjuncts together. *)
Definition gc_R (g : G) (file : Z) (r : G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  res_w file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g
  /\ (snd r = 0 \/ snd r = -1) /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
  /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
  /\ g_direct (fst r) = g_direct g /\ (g_size g <> 0 -> snd r = 0) /\ s_ain (g_strm (fst r)) = 0
  /\ (g_size g = 0 -> g_size (fst r) = 0 \/ 8 <= g_size (fst r)) /\ errno_cellA m'.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g : G).
Variable Σ : rts RT.
(** gz_comp's budget [CB] and live chunks [li] ([compa g] and [lv_of FGz_comp], or [comp g] and 0). *)
Variables (CB : Z) (li : nat).
Local Notation A := (addr (g_self g)).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : bv_unsigned sp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_comp.
Hypothesis HfkE : (length (rt_frames RT Σ) + fk_of FGz_comp <= FRAMES_MAX)%nat.
Hypothesis HcrE : CB <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat li <= LIVE_MAX.
Hypothesis HgfE : gzh sE mE A (Some g).
Hypothesis Hmode : g_mode g = GZ_WRITE.
(** The flush argument, the caller's buffer [ua] (pending input at [ua + off]) and the entry's facts about it. *)
Variables (flush ua : Z).
Hypothesis Hfl : 0 <= flush <= Z_BLOCK.
Hypothesis Hwr : wr_ok sE (g_fd g).
Hypothesis HusE : GzContracts.user_src bsegs mE sp A g.
Hypothesis HcellE : forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
  bytes_at bsegs mE (A + GZ_OFF_STRM) (le8 (wz (ua + off))).
Hypothesis HBsE : Forall (fun '(B, n) => 0 < n -> acc bsegs mE B n /\ rng_class RT Σ B n)
  (match s_src (g_strm g) with SrcUser _ off => [(ua + off, s_ain (g_strm g))] | SrcIn _ => [] end).
(** The statements' facts about the entry handle. *)
Hypothesis Hfresh0 : fresh_ok g.
Hypothesis Hmsg0 : msg_ok g.
Hypothesis Hout0 : out_ok g.
Hypothesis Hain0 : s_ain (g_strm g) < 2 ^ 31.
(** 1.4: errno's cell at the entry (the statement's pre). *)
Hypothesis HerrE : errno_cellA mE.

(** What a handle [gh] keeps of the entry's pending input: a caller buffer's pending part lies inside the entry's. *)
Definition gc_sub (mm : mem) (gh : G) : Prop :=
  forall bs off, s_src (g_strm gh) = SrcUser bs off -> s_ain (g_strm gh) <> 0 ->
    bytes_at bsegs mm (A + GZ_OFF_STRM) (le8 (wz (ua + off)))
    /\ exists off0, s_src (g_strm g) = SrcUser bs off0 /\ off0 <= off /\ off + s_ain (g_strm gh) <= off0 + s_ain (g_strm g).

(** The frame's bounds at the entry. *)
Lemma gc_facts : 0x7fff7f800000 <= lo /\ lo + RT_STACK + 256 <= bv_unsigned sp /\ bv_unsigned sp + 16 <= USTACK_TOP
                 /\ bv_unsigned sp mod 16 = 0 /\ rt_sp0 RT Σ - STACK_WIN <= lo.
Proof.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _).
  split; [ul|]. split; [lia|]. split; [exact USPH|]. split; [exact USP16| exact LOW].
Qed.

(** The state block: positive, 8-aligned, below the stack. *)
Lemma gc_Afacts : 0 < A /\ A mod 8 = 0 /\ A + 248 <= lo /\ A + 248 < 2 ^ 47.
Proof.
  pose proof HgfE as [_ HokE]. destruct (HokE g eq_refl) as (_ & HA0 & _).
  pose proof HenvE as (HenvE0 & _).
  pose proof (Halign _ _ _ _ _ _ _ HenvE0) as HAL. inversion HAL as [|? ? HA16 _]. cbn [fst] in HA16.
  pose proof (Hheap _ _ _ _ _ _ _ HenvE0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  unfold GZ_STATE_SIZE in HAlo. pose proof gc_facts as (LOS & LRT & USPH & _ & _).
  split; [exact HA0|]. split; [clear - HA16; Z.div_mod_to_equations; lia|]. split; [exact HAlo| ul].
Qed.

(** The entry's caller buffer: at or above [sp], below the stack top, addressable, of the stack class. *)
Lemma gc_ua : forall bs off0, s_src (g_strm g) = SrcUser bs off0 -> 0 < s_ain (g_strm g) ->
  bv_unsigned sp <= ua /\ 0 <= off0 /\ ua + off0 + s_ain (g_strm g) <= USTACK_TOP
  /\ acc bsegs mE (ua + off0) (s_ain (g_strm g)) /\ rng_class RT Σ (ua + off0) (s_ain (g_strm g)).
Proof.
  intros bs off0 Esrc Ha.
  pose proof HgfE as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hmem as (_ & _ & Huser & _ & _). specialize (Huser ltac:(lia)). rewrite Esrc in Huser.
  destruct Huser as (ua' & Eni & _ & _ & Hua' & Hub' & Ho & Hob).
  pose proof HBsE as HB0. rewrite Esrc in HB0. apply Forall_inv in HB0. cbv beta iota in HB0.
  destruct (HB0 Ha) as [Hacc Hrc].
  pose proof (rng_top RT AF Σ mE _ _ HartE Hrc) as [Hr0 Hr1].
  assert (Hcz : bytes_at bsegs mE (A + GZ_OFF_STRM) (le8 (wz ni))).
  { unfold zs_head in Hzs. pose proof (rw_cells_bytes_at bsegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
    apply bytes_at_app in Hb. exact (proj1 Hb). }
  pose proof (le8_bytes_unique mE _ _ _ (HcellE bs off0 Esrc ltac:(lia)) Hcz) as Ew.
  assert (Eu : ua + off0 = ni).
  { apply (f_equal bv_unsigned) in Ew. rewrite !unsigned_lit in Ew by (unfold USTACK_TOP in *; lia). exact Ew. }
  assert (Hsp : bv_unsigned sp <= ua').
  { apply (HusE bs off0 ua' Esrc ltac:(lia) Hua' ltac:(lia)). rewrite <- Eni. exact Hcz. }
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hacc| exact Hrc].
Qed.

(** gz_comp's body between calls at runtime state [Σc], state [st], memory [mm], with frame cells [fr] at sp - 256
    and [need] credits still to cover (the refund at the exits).  1.4: errno's cell is written (0 before each
    write), so the caller's frame is at [ERRNO_IV] and the cell rides with [ART]. *)
Definition gcI (fl : bool -> bool) (Σc : rts RT) (fr : list cell) (gh : G) (st : St) (mm : mem) (need : Z) : Prop :=
  ck g gh /\ addr (g_self gh) = A
  /\ envA Σc c st mm (owned (Some gh)) (wz (bv_unsigned sp + -256)) tp lo
  /\ frame c sE st mE mm sp ERRNO_IV
  /\ rw_cells bsegs mm (bv_unsigned sp + -256) fr /\ cells_size fr = 256%nat
  /\ g_fd gh = g_fd g /\ g_mode gh = GZ_WRITE
  /\ gz_rel bsegs addr (fun r => zrd (fl r)) zri d_tin d_tout i_tin i_tout dblocks iblocks mm A gh
  /\ gz_ok gh /\ fresh_ok gh /\ msg_ok gh /\ out_ok gh /\ s_ain (g_strm gh) < 2 ^ 31
  /\ GzContracts.user_src bsegs mm sp A gh /\ gc_sub mm gh
  /\ (ART RT Σc mm /\ errno_cellA mm)
  /\ rt_frames RT Σc = rt_frames RT Σ /\ rt_sp0 RT Σc = rt_sp0 RT Σ /\ rt_vsh RT Σc = rt_vsh RT Σ
  /\ rt_credit RT Σ - CB + need <= rt_credit RT Σc
  /\ (length (rt_live RT Σc) <= length (rt_live RT Σ) + li)%nat
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σc) (owned (Some g)) (owned (Some gh)).

(** gz_comp's contract's post at this call. *)
Definition gc_Q (r : G * Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo ERRNO_IV [] (fun r => owned (Some (fst r))) (gc_R g A) r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - CB + Phi (fst r) <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + li)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst r))).

(** A weaker result relation. *)
Lemma gc_post_mono : forall (Σc : rts RT) (R1 R2 : G * Z -> St -> mem -> word -> Prop) (r : G * Z) (s' : St)
    (ms' : machine_state),
  (forall r0 s0' m0' a0', R1 r0 s0' m0' a0' -> R2 r0 s0' m0' a0') ->
  gz_post bsegs (envA Σc) frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo ERRNO_IV []
    (fun r0 => owned (Some (fst r0))) R1 r s' ms' ->
  gz_post bsegs (envA Σc) frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo ERRNO_IV []
    (fun r0 => owned (Some (fst r0))) R2 r s' ms'.
Proof.
  intros Σc R1 R2 r s' ms' HR Hp. unfold gz_post in *.
  destruct Hp as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                  -> & Hfc2 & Henv2 & Hfr2 & Hk2 & HR2).
  exists v0, v1, v2, e0, e1, e2, e3, e4, e5, e6, e7, v3, v4, v5, v6, F2, fc2, m2.
  split; [reflexivity|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|].
  split; [exact Hk2| exact (HR _ _ _ _ HR2)].
Qed.

(** The returned state's post: the env popped back to the entry's [sp], the handle relation, the result's facts. *)
Lemma gcA_post : forall (Σc : rts RT) (gh : G) (r : Z) (st : St) (mm : mem)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (ms : machine_state),
  ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (ret_pc ra) fc None mm (seg_rom bsegs) ->
  frm0 fc ->
  env c st mm (owned (Some gh)) (wz (bv_unsigned sp + -256)) tp lo ->
  tp = wz TP_A -> Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σc)) (owned (Some gh)) ->
  incl (cl_live c) (rt_live RT Σc) -> incl (cl_frames c) (rt_frames RT Σc) ->
  (length (rt_live RT Σc) <= length (cl_live c) + length (owned (Some gh)))%nat ->
  frame c sE st mE mm sp ERRNO_IV -> ART RT Σc mm /\ errno_cellA mm -> mem_inv bsegs mm ->
  stk bsegs mm lo (bv_unsigned sp) ->
  gzh st mm A (Some gh) -> fresh_ok gh -> msg_ok gh -> out_ok gh ->
  w_back g gh -> gz_used gh = gz_used g -> (r = 0 \/ r = -1) -> (g_size g <> 0 -> g_size gh = g_size g) ->
  x_pos (g_x gh) = x_pos (g_x g) -> g_direct gh = g_direct g -> (g_size g <> 0 -> r = 0) ->
  s_ain (g_strm gh) = 0 -> (g_size g = 0 -> g_size gh = 0 \/ 8 <= g_size gh) ->
  gz_post bsegs (envA Σc) frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo ERRNO_IV []
    (fun r0 => owned (Some (fst r0))) (gc_R g A) (gh, r) st ms
  /\ rt_after_f RT Σc (bv_unsigned sp) lo mE (ms_mem ms).
Proof.
  intros Σc gh r st mm t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc ms -> Hfc Henv Htp Hlive Hcl Hcf Hbd Hfr
         [HART Herrno] MI STK Hgf Hfresh Hmsg Hout Hwb Hused Hr Hsz Hpos Hdir Hrz Hain Hsz8.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (Lstk _ _ _ _ _ _ _ HenvE0) as STKE. pose proof STKE as (LO0 & _).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof Hstk as (S1 & _).
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  destruct (stk_split bsegs mm lo (usp + -256) usp STK ltac:(ul)) as [_ STKf].
  pose proof (Lpop c st mm _ sp (wz (usp + -256)) tp lo sE mE (owned (Some g)) Henv HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv2.
  split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split.
    { split; [exact Henv2|]. split; [exact Htp|]. split; [exact Hlive|]. split; [exact Hcl|]. split; [exact Hcf| exact Hbd]. }
    split; [exact Hfr|]. split; [apply keeps_nil|].
    unfold gc_R. cbn [fst snd].
    split.
    { split; [split; [rewrite gzw_wz; reflexivity| exact Hgf]|]. split; [exact Hfresh| split; [exact Hmsg| exact Hout]]. }
    split; [exact Hwb|]. split; [exact Hused|]. split; [exact Hr|]. split; [exact Hsz|]. split; [exact Hpos|].
    split; [intros _; exact Hain|]. split; [exact Hdir|]. split; [exact Hrz|]. split; [exact Hain|].
    split; [exact Hsz8| exact Herrno].
  - cbn [ms_mem]. split; [exact HART| split; [exact MI| exact STK]].
Qed.

(** [gc_sub] at a memory that agrees on the next_in cell. *)
Lemma gc_sub_agree : forall mm m2 gh, gc_sub mm gh -> agree_on mm m2 (A + GZ_OFF_STRM) 8 -> gc_sub m2 gh.
Proof.
  intros mm m2 gh H Hag bs off E1 E2. destruct (H bs off E1 E2) as [Hb Hr]. split; [| exact Hr].
  eapply bytes_at_agree; [exact Hb|]. intros x Hx. rewrite length_le8 in Hx.
  first [apply Hag; lia | symmetry; apply Hag; lia].
Qed.

(** [gc_sub] after taking [k] pending bytes (next_in moved from [ni] to [ni + k]). *)
Lemma gc_sub_adv : forall mm m2 (gh : G) k ni, gc_sub mm gh -> 0 <= k <= s_ain (g_strm gh) -> 0 <= ni < 2 ^ 63 ->
  bytes_at bsegs mm (A + GZ_OFF_STRM) (le8 (wz ni)) -> bytes_at bsegs m2 (A + GZ_OFF_STRM) (le8 (wz (ni + k))) ->
  gc_sub m2 (in_advance k gh).
Proof.
  intros mm m2 gh k ni H Hk Hni Hc1 Hc2 bs off E1 E2.
  unfold in_advance in E1, E2. cbn [set_ain set_src set_strm g_strm s_src s_ain] in E1, E2.
  destruct (s_src (g_strm gh)) as [off'|bs' off'] eqn:Es; [discriminate|]. injection E1 as <- <-.
  destruct (H bs' off' Es ltac:(lia)) as (Hc & off0 & Esrc0 & H1 & H2).
  destruct (gc_ua bs' off0 Esrc0 ltac:(lia)) as (Hspu & Hoff0 & Htop & _ & Hrng0).
  pose proof (rng_top RT AF Σ mE _ _ HartE Hrng0) as [Hr0 _].
  pose proof (le8_bytes_unique mm _ _ _ Hc Hc1) as Ew.
  assert (Eu : ua + off' = ni).
  { apply (f_equal bv_unsigned) in Ew. rewrite !unsigned_lit in Ew by (unfold USTACK_TOP in *; lia). exact Ew. }
  split.
  - replace (ua + (off' + k)) with (ni + k) by lia. exact Hc2.
  - exists off0. split; [exact Esrc0|]. unfold in_advance. cbn [set_ain set_src set_strm g_strm s_ain]. lia.
Qed.

(** The potential is not negative. *)
Lemma gc_Phi_nn : forall gh : G, gz_ok gh -> 0 <= Phi gh.
Proof.
  intros gh Hok. pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & _ & _ & Hai & _).
  unfold gz_PhiN, gz_ind, gz_phi.
  destruct (s_ain (g_strm gh) =? 0); destruct (s_z (g_strm gh)) as [|d|i];
    try pose proof (Hphi d); nia.
Qed.

(** A write's caller buffer [(ni, put)] (the pending input from next_in): addressable and classified, whether it
    lies in [in] (a live chunk the handle owns) or in the caller's buffer (the entry's, [gc_sub] / [gc_ua]). *)
Lemma gcA_wbs : forall (fl : bool -> bool) (Σc : rts RT) (fr : list cell) (gh : G) (st : St) (mm : mem) (need : Z)
    (inp outp nxt start skip ni no how eof past rst ao put : Z),
  gcI fl Σc fr gh st mm need ->
  gz_fields addr gh inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks mm gh inp outp ni ->
  bytes_at bsegs mm (A + GZ_OFF_STRM) (le8 (wz ni)) ->
  g_size gh <> 0 -> 0 < s_ain (g_strm gh) -> 0 <= put <= s_ain (g_strm gh) ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs mm B n /\ rng_class RT Σc B n) [(ni, put)].
Proof.
  intros fl Σc fr gh st mm need inp outp nxt start skip ni no how eof past rst ao put Hgi Hf Hmem Hcell Hsz Ha Hput.
  apply Forall_cons; [| apply Forall_nil]. intros Hput0.
  destruct Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                   & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hf as (Hfi & _ & _ & _ & _ & _ & Hfni & _). pose proof Hmem as (_ & _ & Huser & _ & _).
  specialize (Hfni ltac:(lia)). specialize (Huser ltac:(lia)).
  revert Hfni Huser. destruct (s_src (g_strm gh)) as [off|bs off] eqn:Esrc; intros Hfni Huser.
  - destruct Huser as [Ho Hob]. destruct (Hfi Hsz) as (p & Ep & Einp).
    assert (Hin : In (p, zlen (b_data (g_in gh))) (owned (Some gh))).
    { cbn [GzContracts.owned gz_allocs]. right. apply in_owned_in; [exact Hsz| exact Ep]. }
    rewrite Forall_forall in Hlive. pose proof (Hlive _ Hin) as IN. cbn [fst snd] in IN.
    pose proof (proj2 (af_acc_live RT AF Σc mm (addr p) (zlen (b_data (g_in gh))) HART IN)) as Hacc.
    split.
    + unfold acc in *. intros i Hi. specialize (Hacc (ni - addr p + i) ltac:(lia)).
      replace (addr p + (ni - addr p + i)) with (ni + i) in Hacc by lia. exact Hacc.
    + left. exists (addr p), (zlen (b_data (g_in gh))). split; [exact IN| lia].
  - destruct Huser as (ua' & Eni & _ & _ & Hua' & Hub' & Ho & Hob).
    destruct (Hsub bs off Esrc ltac:(lia)) as (Hc & off0 & Esrc0 & Ho1 & Ho2).
    destruct (gc_ua bs off0 Esrc0 ltac:(lia)) as (Hspu & Hoff0 & Htop & Hacc0 & Hrng0).
    pose proof (le8_bytes_unique mm _ _ _ Hc Hcell) as Ew.
    pose proof (rng_top RT AF Σ mE _ _ HartE Hrng0) as [Hr0 _].
    assert (Eu : ua + off = ni).
    { apply (f_equal bv_unsigned) in Ew. rewrite !unsigned_lit in Ew by (unfold USTACK_TOP in *; lia). exact Ew. }
    pose proof HcallE as (_ & LOW & _ & _ & _). pose proof Hstk as (S1 & _).
    apply (gc_bs_mid Σ Σc mE mm (bv_unsigned sp) (ua + off0) (s_ain (g_strm g)) ni put HartE HART SP0 VSH);
      [unfold RT_STACK in S1; lia| lia| lia| lia| lia| lia| exact Hacc0| exact Hrng0].
Qed.

(** zlib 1.4: gz_comp's own store of 0 into errno (before each write, PGzcompWB's gc_w4e / gc_w11e): [gcI] at the
    memory after it.  The store is a client write ([law_client_write] at [Hcl_errno]); everything the handle owns,
    the frame and the caller's buffer lie apart from the cell. *)
Lemma gcI_errno : forall (fl : bool -> bool) (Σc : rts RT) (fr : list cell) (gh : G) (st : St) (mm m' : mem) (need : Z),
  gcI fl Σc fr gh st mm need -> munch [(TP_A - 164, TP_A - 160)] mm m' -> wmono bsegs mm m' -> mem_inv bsegs m' ->
  errno_cellA m' -> gcI fl Σc fr gh st m' need.
Proof.
  intros fl Σc fr gh st mm m' need Hgi MU WM MI' He'.
  destruct Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                   & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hai & _).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive. specialize (Hlive (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hlive. rewrite Hself in Hlive. exact Hlive. }
  pose proof (gc_errno_far Σc mm A 248 HART INA) as Hfar.
  pose proof (Lcsep c st mm (owned (Some gh)) (wz (usp + -256)) tp lo (TP_A - 164) 4 Henv0 (Hcl_errno c st _)) as Hsep.
  destruct (Lcw c st mm m' (owned (Some gh)) (wz (usp + -256)) tp lo (TP_A - 164) 4 Henv0 (Hcl_errno c st _) MU WM MI')
    as [Henv1 Hfr1].
  assert (Hab : forall x : word, usp <= bv_unsigned x -> m' x = mm x).
  { intros x Hx. apply MU. cbn [outside]. split; [unfold TP_A; ul| exact I]. }
  assert (HKp : keeps bsegs (gz_fp addr dblocks iblocks gh) mm m').
  { apply (munch_keeps bsegs [(TP_A - 164, TP_A - 160)] _ mm m' MU WM). intros x Hx.
    change (gz_fp addr dblocks iblocks gh) with (fp_of addr (owned (Some gh))) in Hx.
    pose proof (gc_sep_outside _ (TP_A - 164) 4 x Hsep Hx) as Hn.
    cbn [outside]. split; [unfold TP_A in *; lia| exact I]. }
  assert (Hag : agree_on mm m' (A + GZ_OFF_STRM) 8).
  { apply (gc_agree_munch mm m' (TP_A - 164) (TP_A - 160) _ _ MU). unfold GZ_OFF_STRM. lia. }
  split; [exact Hck|]. split; [exact Hself|].
  split; [exact (conj Henv1 (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd)))))|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st mm m' sp (wz (usp + -256)) _ ERRNO_IV Hfr1
                                                ltac:(rewrite ESP1; lia) (fun x H => H)))|].
  split.
  { apply (rw_cells_transport bsegs [(TP_A - 164, TP_A - 160)] mm m' _ _ FR MU WM). rewrite Hfrsz.
    cbn [disjoint_from]. split; [unfold TP_A; ul| exact I]. }
  split; [exact Hfrsz|]. split; [exact Efd|]. split; [exact Emd|].
  split.
  { rewrite <- Hself. apply (gz_rel_keepA fl mm m' gh); [rewrite Hself; exact Hrel| lia| exact HKp|].
    rewrite Hself. exact (user_keep_premise mm m' sp A gh Hus Hab). }
  split; [exact Hok|]. split; [exact Hfresh|]. split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hain31|].
  split; [exact (user_src_agree mm m' sp A gh Hus Hag)|].
  split; [exact (gc_sub_agree mm m' gh Hsub Hag)|].
  split.
  { split; [| exact He'].
    apply (ART_of_munch RT AF Σc mm m' _ lo HART ltac:(rewrite SP0; exact LOW) MU WM).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; left. apply gc_errA_static.
    unfold TP_A in *. lia. }
  split; [exact FRS|]. split; [exact SP0|]. split; [exact VSH|]. split; [exact CR|]. split; [exact LV| exact LK].
Qed.

(** zlib 1.4: gz_comp's store [state->again = 0] (before each write, inside PGzcompWB's gc_w4 / gc_w11): [gcI] for
    [set_again 0 gh] at the memory after it, from the handle relation's parts before the store and the walk's head
    after it. *)
Lemma gcI_again : forall (fl : bool -> bool) (Σc : rts RT) (fr : list cell) (gh : G) (st : St) (mm m' : mem) (need : Z)
    (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 : list byte),
  gcI fl Σc fr gh st mm need ->
  rw_cells bsegs mm A (head_cells addr gh nxt inp outp start skip how eof past rst pad0 pad1) ->
  rw_cells bsegs mm (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm gh)) ti no ao to p1 p2) ->
  gz_fields addr gh inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks mm gh inp outp ni ->
  gz_zstate bsegs (fun r => zrd (fl r)) zri d_tin d_tout i_tin i_tout mm (A + GZ_OFF_STRM) gh ti to ->
  rw_cells bsegs m' A
    (gz_head (x_have (g_x gh)) nxt (x_pos (g_x gh)) (g_mode gh) (g_fd gh) (addr (fst (g_path gh))) (g_size gh)
             (g_want gh) inp outp (g_direct gh) how start eof past (g_level gh) (g_strategy gh) rst skip (g_seek gh)
             (g_err gh) (msg_addr addr gh) (pad0_ag 0 (pad0_14 gh pad0)) pad1) ->
  munch [(A + 76, A + 80)] mm m' -> wmono bsegs mm m' -> mem_inv bsegs m' ->
  gcI fl Σc fr (set_again 0 gh) st m' need.
Proof.
  intros fl Σc fr gh st mm m' need nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hgi Hhead Hzs Hfields Hmem Hz GH' MU WM MI'.
  destruct Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                   & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive. specialize (Hlive (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hlive. rewrite Hself in Hlive. exact Hlive. }
  assert (HinS : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some gh)))).
  { unfold fp_of. cbn [GzContracts.owned gz_allocs map fst snd]. left. rewrite Hself. reflexivity. }
  pose proof (gc_errno_far Σc mm A 248 HART INA) as Hfar.
  destruct Hrel as (nxt0 & inp0 & outp0 & start0 & skip0 & ni0 & no0 & ti0 & to0 & how0 & eof0 & past0 & rst0 & ao0 & pad00
                    & pad10 & p10 & p20 & _ & _ & _ & _ & _ & Hdisj & Hrng).
  assert (MU' : munch ((lo, bv_unsigned (wz (usp + -256))) :: fp_of addr (owned (Some gh))) mm m').
  { eapply munch_weaken; [|exact MU]. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq HinS) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c st mm m' _ _ tp lo Henv0 MU' WM MI') as [Henv1 Hfr1].
  assert (ART1 : ART RT Σc m').
  { apply (ART_of_munch RT AF Σc mm m' _ lo HART ltac:(rewrite SP0; exact LOW) MU WM).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }
  assert (Hzs' : rw_cells bsegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm gh)) ti no ao to p1 p2)).
  { apply (gc_cells_munch mm m' (A + 76) (A + 80) _ _ Hzs MU). left. unfold GZ_OFF_STRM. lia. }
  assert (Hag : agree_on mm m' (A + GZ_OFF_STRM) 8).
  { apply (gc_agree_munch mm m' (A + 76) (A + 80) _ _ MU). left. unfold GZ_OFF_STRM. lia. }
  assert (Hrel' : gz_rel bsegs addr (fun r => zrd (fl r)) zri d_tin d_tout i_tin i_tout dblocks iblocks m' A
                    (set_again 0 gh)).
  { rewrite <- Hself.
    apply (gc_rel_again fl mm m' gh nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2);
      rewrite ?Hself; assumption. }
  split; [apply (ck_same g gh); [exact Hck| reflexivity ..]|]. split; [exact Hself|].
  split; [exact (conj Henv1 (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd)))))|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st mm m' sp (wz (usp + -256)) [] ERRNO_IV Hfr1
                                                ltac:(rewrite ESP1; lia) (fun x H => I)))|].
  split; [apply (gc_cells_munch mm m' (A + 76) (A + 80) _ _ FR MU); left; ul|].
  split; [exact Hfrsz|]. split; [exact Efd|]. split; [exact Emd|].
  split; [exact Hrel'|].
  split; [apply gz_ok_again; [exact Hok| unfold in_int; lia]|].
  split; [exact Hfresh|]. split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hain31|].
  split; [exact (user_src_agree mm m' sp A (set_again 0 gh) Hus Hag)|].
  split; [exact (gc_sub_agree mm m' (set_again 0 gh) Hsub Hag)|].
  split.
  { split; [exact ART1|]. apply (gc_errno_munch1 mm m' (A + 76) (A + 80) Herrno MU WM). lia. }
  split; [exact FRS|]. split; [exact SP0|]. split; [exact VSH|]. split; [exact CR|]. split; [exact LV| exact LK].
Qed.

(** The direct write loop's registers (PGzcompWB's dregs at this frame, B: s11 = 2^31 - 1, s6 = [x9]). *)
Local Notation dregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x9 t3 t4 t5 t6 :=
  (mkR rr (wz (bv_unsigned sp + -256)) gp tp t0 t1 t2 (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz 6311028) (wz (A + 144)) (wz (A + 76)) (wz (A + 28)) x9 (wz (788878 + SHB))
       (wz ((A + 136) ≫ 3 + SHB)) (wz ((A + 28) ≫ 3 + SHB)) (wz ((A + 76) ≫ 3 + SHB)) (wz 2147483647) t3 t4 t5 t6).

(** The direct loop's write: from the loop's head at [GZC_DL] ([have] = avail_in pending), errno and again
    cleared (1.4), the walk to write(fd, next_in, put), the call, and its return at [GZC_DW]: the handle is
    [set_again 0 gh], the memory what write left; the rest of the model run is the continuation's. *)
Lemma gcA_dw : forall (Σc : rts RT) (PMb : Model -> Prop) (mob : Model) (gh : G) (st : St) (mm : mem)
    (lc l120 : list byte) (w128 w136 w144 : word) (need : Z) (rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x9 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config) (Kc : Z + Z -> @M St (G * Z)),
  fdfs_only PMb -> mat_stable PMb -> frm0 fc ->
  ASTA RT Σc (pin PMb mob) (eq (MS (dregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x9 t3 t4 t5 t6)
                                   F (wz GZC_DL) fc None mm (seg_rom bsegs))) cf ->
  gcI (fun r => r) Σc (gc_frameD lc (wz flush) (wz A) l120 w128 w136 w144 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) gh st mm need ->
  g_size gh <> 0 -> 0 < s_ain (g_strm gh) -> 0 <= need ->
  (forall (Σ1 : rts RT) (st1 : St) (m1 : mem) (u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 : word)
          (F1 : bvmap 5 word) (fc1 : bv 32) (cf1 : config),
     frm0 fc1 ->
     ASTA RT Σ1 (fun _ => True)
       (eq (MS (dregs (wz GZC_DW) u0 u1 u2 (wz (Z.min (s_ain (g_strm gh)) GZ_MAXPUT)) e1 e2 e3 e4 e5 e6 e7 x9
                      u3 u4 u5 u6)
               F1 (wz GZC_DW) fc1 None m1 (seg_rom bsegs))) cf1 ->
     gcI (fun r => r) Σ1 (gc_frameD lc (wz flush) (wz A) l120 w128 w136 w144 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
         (set_again 0 gh) st1 m1 need ->
     implMA (Kc (inl (Z.min (s_ain (g_strm gh)) GZ_MAXPUT))) st1 gc_Q cf1) ->
  implMA (gbind gops (c_write gops (g_fd gh) (firstn (Z.to_nat (Z.min (s_ain (g_strm gh)) GZ_MAXPUT)) (in_avail gh)))
                Kc) st gc_Q cf.
Proof.
  intros Σc PMb mob gh st mm lc l120 w128 w136 w144 need rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x9 t3 t4 t5 t6 F fc cf Kc
         Hfd Hms Hfc HA HgiE Hsz Ha Hneed HKc.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _ & S3 & _ & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  (* errno = 0 (the client's cell) *)
  pose proof HgiE as (_ & _ & (HenvX & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (HARTX & (ev & ERX)) & _
                      & SP0X & _).
  pose proof (Lmi _ _ _ _ _ _ _ HenvX) as MIX.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gc_w4e RT AF).
    all: first [exact (addr (g_self g)) | exact HA0 | exact HA8 | exact HAh | exact HARTX | rewrite SP0X; exact LOW
               | exact ERX | exact MIX]. }
  intros c0 HA0x.
  destruct (ASTA_unpack RT Σc _ _ c0 HA0x) as (ms0 & (m0 & a0' & -> & ER0 & MU0 & WM0 & MI0) & HA0'). clear HA0x.
  pose proof (gcI_errno (fun r => r) Σc _ gh st mm m0 need HgiE MU0 WM0 MI0 (gc_errno_intro _ _ ER0)) as Hgi0.
  (* again = 0, then to write(fd, next_in, put) *)
  pose proof Hgi0 as (_ & Hself0 & (Henv00 & _ & Hlive0 & _) & _ & _ & _ & _ & _ & Hrel0 & Hok0 & _ & _ & _ & Hain310 & _
                      & _ & (HART0 & _) & _ & SP00 & _).
  pose proof Hok0 as (_ & _ & _ & _ & Hfdr0 & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv00) as MI00.
  assert (INA0 : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive0. specialize (Hlive0 (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hlive0. rewrite Hself0 in Hlive0. exact Hlive0. }
  destruct Hrel0 as (nxt0 & inp0 & outp0 & start0 & skip0 & ni0 & no0 & ti0 & to0 & how0 & eof0 & past0 & rst0 & ao0 & pad00
                     & pad10 & p10 & p20 & Hhead0 & Hzs0 & Hfields0 & Hmem0 & Hz0 & Hdisj0 & Hrng0).
  pose proof Hzs0 as Hzs0w. unfold GZ_OFF_STRM in Hzs0w.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ c0 Hms HA0').
  { intros ms <-. eapply (gc_w4 RT AF).
    all: first [exact (addr (g_self g)) | exact HA0 | exact HA8 | exact HAh | exact HART0 | rewrite SP00; exact LOW
               | exact INA0 | exact Hhead0 | exact Hzs0w | exact MI00 | unfold in_int in Hfdr0; lia | lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σc _ _ c1 HA1x)
    as (ms1 & (m1 & u0 & u1 & u2 & u3 & u4 & u5 & u6 & -> & GH1 & ZS1 & MU1 & WM1 & MI1) & HA1). clear HA1x.
  pose proof (gcI_again (fun r => r) Σc _ gh st m0 m1 need nxt0 inp0 outp0 start0 skip0 ni0 no0 ti0 to0 how0 eof0 past0
                rst0 ao0 pad00 pad10 p10 p20 Hgi0 Hhead0 Hzs0 Hfields0 Hmem0 Hz0 GH1 MU1 WM1 MI1) as Hgi.
  set (ga := set_again 0 gh) in *.
  assert (Eain : s_ain (g_strm ga) = s_ain (g_strm gh)) by reflexivity.
  assert (Hsza : g_size ga <> 0) by exact Hsz.
  (* the call, on the handle [ga] at [m1] *)
  pose proof Hgi as Hgi1.
  destruct Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                   & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hok as (_ & _ & _ & _ & Hfdr & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive. specialize (Hlive (g_self ga, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hlive. rewrite Hself in Hlive. exact Hlive. }
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold GZ_OFF_STRM in Hzs.
  assert (Hcz : bytes_at bsegs m1 (A + GZ_OFF_STRM) (le8 (wz ni))).
  { unfold zs_head in Hzs. pose proof (rw_cells_bytes_at bsegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
    apply bytes_at_app in Hb. unfold GZ_OFF_STRM. exact (proj1 Hb). }
  (* the walk's next_in is the handle's *)
  assert (Eni : wz ni0 = wz ni).
  { assert (Hcz0 : bytes_at bsegs m1 (A + GZ_OFF_STRM) (le8 (wz ni0))).
    { unfold zs_head in ZS1. pose proof (rw_cells_bytes_at bsegs _ _ _ ZS1) as Hb. cbn [cells_bytes cbytes] in Hb.
      apply bytes_at_app in Hb. unfold GZ_OFF_STRM. exact (proj1 Hb). }
    exact (le8_bytes_unique m1 _ _ _ Hcz0 Hcz). }
  set (put := Z.min (s_ain (g_strm gh)) GZ_MAXPUT) in *.
  assert (Hput : 0 < put <= s_ain (g_strm gh) /\ put <= 2 ^ 30) by (subst put; unfold GZ_MAXPUT; lia).
  rewrite Eni in HA1.
  change (g_fd gh) with (g_fd ga). change (in_avail gh) with (in_avail ga).
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  assert (Hlen : zlen (firstn (Z.to_nat put) (in_avail ga)) = put).
  { pose proof (in_avail_lenA m1 ga inp outp ni Hmem ltac:(lia) ltac:(lia)) as L.
    unfold zlen in *. rewrite length_firstn. lia. }
  pose proof (WRA (owned (Some ga)) (g_fd ga) ni (firstn (Z.to_nat put) (in_avail ga)) Hfdr
                ltac:(rewrite Hlen; lia)) as WC.
  unfold call_contract_A in WC. rewrite Hcpcw in WC.
  eapply implMA_mono.
  { eapply WC. 15: exact HA1.
    - exact (conj Henv0 (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
    - cbv beta. split; [rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr Hwr)|].
      split; [apply bytes_at_firstn; exact (avail_bytesA m1 ga inp outp ni nxt start skip no how eof past rst ao Hfields
                                                          Hmem Hsza ltac:(lia) ltac:(lia))|].
      split; [rewrite gzw_wz; reflexivity|]. split; [reflexivity|]. split; [rewrite Hlen; reflexivity|].
      rewrite Hlen. apply (write_place_inA m1 ga inp outp nxt start skip ni no how eof past rst ao sp (wz (usp + -256)) A put
               Hsza Hfields Hmem ltac:(lia) ltac:(lia) Hus Hcz). rewrite ESP1. lia.
    - rewrite Hlen. exact (gcA_wbs (fun r => r) Σc _ ga st m1 need inp outp nxt start skip ni no how eof past rst ao
                             put Hgi1 Hfields Hmem Hcz Hsza ltac:(lia) ltac:(lia)).
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP0; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σc VSH). lia.
    - rewrite FRS. lia.
    - lia.
    - lia. }
  intros r st1 cf1 (Σ1 & HCa & FRS1 & CR1 & SP1 & VS1 & LV1 & LK1). cbv beta.
  destruct (ASTA_unpack RT Σ1 _ _ cf1 HCa) as (ms' & (Hpost & Haft) & HC'). clear HCa.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & HR2).
  destruct HR2 as [-> Ee0]. rewrite Hlen in Ee0. subst e0.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2).
  rewrite ret_pc_even in HC' by (unfold GZC_DW; lia).
  assert (Hab : forall x : word, usp <= bv_unsigned x -> m2 x = m1 x).
  { intros x Hx. apply (Labove c st st1 m1 m2 (wz (usp + -256)) [] x Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (HinS : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some ga)))).
  { unfold fp_of. cbn [GzContracts.owned gz_allocs map fst snd]. left. rewrite Hself. reflexivity. }
  assert (Hag : agree_on m1 m2 (A + GZ_OFF_STRM) 8).
  { eapply keeps_agree_iv; [exact Hk2| exact HinS| unfold GZ_OFF_STRM; lia| unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia]. }
  rewrite Hlen. apply (HKc Σ1 st1 m2 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 F2 fc2 cf1 Hfc2 HC').
  split; [exact Hck|]. split; [exact Hself|]. split; [exact Henv2|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st1 m1 m2 sp (wz (usp + -256)) [] ERRNO_IV Hfr2
                                                ltac:(rewrite ESP1; lia) (fun x H => I)))|].
  split.
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st1 m1 m2 (wz (usp + -256)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  split; [exact Hfrsz|]. split; [exact Efd|]. split; [exact Emd|].
  split.
  { rewrite <- Hself. apply (gz_rel_keepA (fun r => r) m1 m2 ga); [rewrite Hself; exact Hrel| lia| exact Hk2|].
    rewrite Hself. exact (user_keep_premise m1 m2 sp A ga Hus Hab). }
  split; [exact Hok|]. split; [exact Hfresh|]. split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hain31|].
  split; [exact (user_src_agree m1 m2 sp A ga Hus Hag)|].
  split; [exact (gc_sub_agree m1 m2 ga Hsub Hag)|].
  split; [exact (conj ART2 (gc_errno_frame _ _ _ _ _ _ Hfr2 Herrno))|].
  split; [rewrite FRS1; exact FRS|]. split; [rewrite SP1; exact SP0|].
  split; [rewrite VS1; exact VSH|]. split; [lia|]. split; [lia|].
  exact (live_keep_trans _ _ _ _ _ _ _ LK LK1).
Qed.

(** The direct loop ([gz_direct_loop]): from its head at [GZC_DL] with input pending, each round's write and its
    advance (gc_w5l back to the head; gc_w5z and the return when all is written), by induction on the fuel.  The
    credit still to cover is the handle's potential, which only drops.  1.4: each round's handle is
    [set_again 0] of the last. *)
Lemma gcA_dl : forall (n : nat) (Σc : rts RT) (PMb : Model -> Prop) (mob : Model) (gh : G) (st : St) (mm : mem)
    (lc l120 : list byte) (w128 w136 w144 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config),
  fdfs_only PMb -> mat_stable PMb -> frm0 fc ->
  ASTA RT Σc (pin PMb mob) (eq (MS (dregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x9 t3 t4 t5 t6)
                                   F (wz GZC_DL) fc None mm (seg_rom bsegs))) cf ->
  gcI (fun r => r) Σc (gc_frameD lc (wz flush) (wz A) l120 w128 w136 w144 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) gh st mm (Phi gh) ->
  g_size gh <> 0 -> g_direct gh <> 0 -> 0 < s_ain (g_strm gh) -> (g_size g = 0 -> 8 <= g_size gh) ->
  implMA (gz_direct_loop gops n gh) st gc_Q cf.
Proof.
  induction n as [|n IH]; intros Σc PMb mob gh st mm lc l120 w128 w136 w144 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x9 t3 t4 t5 t6
                          F fc cf Hfd Hms Hfc HA Hgi Hsz Hdn Ha Hs8.
  { cbn [gz_direct_loop]. rewrite gunr_munr. apply implMA_unr. }
  cbn [gz_direct_loop]. rewrite (proj2 (Z.eqb_neq (s_ain (g_strm gh)) 0) ltac:(lia)). cbv zeta.
  pose proof Hgi as (_ & _ & _ & _ & _ & _ & _ & _ & HrelX & HokX & _).
  destruct HrelX as (nxtX & inpX & outpX & startX & skipX & niX & noX & tiX & toX & howX & eofX & pastX & rstX & aoX
                     & pad0X & pad1X & p1X & p2X & _ & _ & _ & HmemX & _).
  rewrite (in_read_long gops _ (set_again 0 gh) _
             (GzStale.gz_mem_long bsegs addr dblocks iblocks mm gh inpX outpX niX HmemX)).
  cbv beta.
  try change (g_fd (set_again 0 gh)) with (g_fd gh).
  try change (in_avail (set_again 0 gh)) with (in_avail gh).
  apply (gcA_dw Σc PMb mob gh st mm lc l120 w128 w136 w144 (Phi gh) rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x9 t3 t4 t5 t6 F fc
           cf _ Hfd Hms Hfc HA Hgi Hsz Ha (gc_Phi_nn gh HokX)).
  clear HmemX.
  intros Σ1 st1 m1 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 F1 fc1 cf1 Hfc1 HA1 Hgi1. cbv beta iota.
  set (ga := set_again 0 gh) in *.
  assert (Eain : s_ain (g_strm ga) = s_ain (g_strm gh)) by reflexivity.
  assert (Hsza : g_size ga <> 0) by exact Hsz.
  assert (Hdna : g_direct ga <> 0) by exact Hdn.
  set (put := Z.min (s_ain (g_strm gh)) GZ_MAXPUT) in *.
  assert (Hput : 0 < put <= s_ain (g_strm ga)) by (subst put; unfold GZ_MAXPUT; lia).
  pose proof Hgi1 as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                      & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  assert (INA : In (A, 248) (rt_live RT Σ1)).
  { rewrite Forall_forall in Hlive. specialize (Hlive (g_self ga, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hlive. rewrite Hself in Hlive. exact Hlive. }
  pose proof (gc_errno_far Σ1 m1 A 248 HART INA) as Hfar.
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold GZ_OFF_STRM in Hzs.
  pose proof (gc_ni_rng m1 ga inp outp nxt start skip ni no how eof past rst ao Hfields Hmem Hrng Hsza ltac:(lia))
    as [Hni0 Hni1].
  assert (Hc1 : bytes_at bsegs m1 (A + GZ_OFF_STRM) (le8 (wz ni))).
  { unfold zs_head in Hzs. pose proof (rw_cells_bytes_at bsegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
    apply bytes_at_app in Hb. unfold GZ_OFF_STRM. exact (proj1 Hb). }
  pose proof (asta_pin RT Σ1 _ _ cf1 HA1) as HA1p.
  destruct (Z.ltb_spec put (s_ain (g_strm ga))) as [Hlt|Hge].
  - (* input left: advance, back to the head *)
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _ _ cf1 mat_stable_true HA1p).
    { intros ms <-. eapply (gc_w5l RT AF).
      all: first [exact (addr (g_self g)) | exact HA0 | exact HA8 | exact HAh | exact HART | rewrite SP0; exact LOW
                 | exact INA | exact Hhead | exact Hzs | exact MI | lia]. }
    intros c2 HA2x.
    destruct (ASTA_unpack RT Σ1 _ _ c2 HA2x) as (ms2 & (m2 & v0 & v1 & v2 & v3 & -> & GH2 & ZP2 & MU2 & WM2 & MI2) & HA2).
    clear HA2x.
    assert (HinS : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some ga)))).
    { unfold fp_of. cbn [GzContracts.owned gz_allocs map fst snd]. left. rewrite Hself. reflexivity. }
    assert (MU2' : munch ((lo, bv_unsigned (wz (usp + -256))) :: fp_of addr (owned (Some ga))) m1 m2).
    { eapply munch_weaken; [|exact MU2]. intros xq Hxq. destruct Hxq as [_ Hxq].
      pose proof (outside_in _ _ _ _ Hxq HinS) as Hn. unfold GZ_STATE_SIZE in Hn.
      cbn [outside]. split; [lia| exact I]. }
    destruct (Lown c st1 m1 m2 _ _ tp lo Henv0 MU2' WM2 MI2) as [Henv2a Hfr2].
    assert (ART2 : ART RT Σ1 m2).
    { apply (ART_of_munch RT AF Σ1 m1 m2 _ lo HART ltac:(rewrite SP0; exact LOW) MU2 WM2).
      apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
      split; [exact INA| lia]. }
    assert (Hc2 : bytes_at bsegs m2 (A + GZ_OFF_STRM) (le8 (wz (ni + put)))).
    { unfold zs_head in ZP2. pose proof (rw_cells_bytes_at bsegs _ _ _ ZP2) as Hb. cbn [cells_bytes cbytes] in Hb.
      apply bytes_at_app in Hb. unfold GZ_OFF_STRM. exact (proj1 Hb). }
    eapply (IH Σ1 (fun _ => True) (cfg_model cf1) (in_advance put ga) st1 m2 lc l120 w128 w136 w144 _ _ _ _ _ _ _ _ _ _ _ _
               _ _ _ _ _ F1 fc1 c2 fdfs_only_true mat_stable_true Hfc1 HA2).
    + split; [exact (ck_adv g ga put Hck ltac:(lia))|]. split; [exact Hself|].
      split; [split; [rewrite owned_advanceA; exact Henv2a|]; split; [exact Htp|];
              split; [rewrite owned_advanceA; exact Hlive|]; split; [exact Hcl|]; split; [exact Hcf|];
              rewrite owned_advanceA; exact Hbd|].
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st1 st1 m1 m2 sp (wz (usp + -256)) [] ERRNO_IV Hfr2
                                                    ltac:(rewrite ESP1; lia) (fun x H => I)))|].
      split.
      { eapply rw_cells_transport; [exact FR| exact MU2| exact WM2|]. rewrite Hfrsz. cbn [disjoint_from].
        split; [ul| exact I]. }
      split; [exact Hfrsz|]. split; [exact Efd|]. split; [exact Emd|].
      split.
      { rewrite <- Hself.
        apply (rel_in_advanceA (fun r => r) m1 m2 ga put nxt inp outp start skip ni no ti to how eof past rst ao pad0
                 pad1 p1 p2); [rewrite Hself; exact GH2| exact Hfields| exact Hmem| rewrite Hself; exact Hz| exact Hdisj
                               | exact Hrng| rewrite Hself; exact MU2| exact WM2| rewrite Hself; exact ZP2| lia]. }
      split; [exact (gz_ok_advance ga put Hok ltac:(lia))|].
      split; [split; [intros Hs0; exfalso; exact (Hsza Hs0)| intros Hdd; exact (proj2 Hfresh Hdd)]|].
      split; [exact Hmsg|].
      split; [unfold out_ok, comp_live; intros (_ & _ & Hdz); exfalso; exact (Hdna Hdz)|].
      split; [unfold in_advance; cbn [set_ain set_src set_strm g_strm s_ain]; lia|].
      split; [exact (user_src_advanceA m1 m2 sp A ga inp outp ni put Hus Hmem Hc1 Hc2 ltac:(lia))|].
      split; [exact (gc_sub_adv m1 m2 ga put ni Hsub ltac:(lia) ltac:(lia) Hc1 Hc2)|].
      split; [split; [exact ART2| apply (gc_errno_munch1 m1 m2 _ _ Herrno MU2 WM2); lia]|].
      split; [exact FRS|]. split; [exact SP0|]. split; [exact VSH|].
      split; [pose proof (gc_Phi_adv ga put ltac:(lia)); change (Phi ga) with (Phi gh) in *; lia|]. split; [exact LV|].
      rewrite owned_advanceA. exact LK.
    + exact Hsza.
    + exact Hdna.
    + unfold in_advance. cbn [set_ain set_src set_strm g_strm s_ain]. lia.
    + exact Hs8.
  - (* all written: return 0 *)
    assert (Ep : put = s_ain (g_strm ga)) by lia.
    destruct n as [|n].
    { cbn [gz_direct_loop]. rewrite gunr_munr. apply implMA_unr. }
    cbn [gz_direct_loop]. unfold in_advance at 1. cbn [set_ain set_src set_strm g_strm s_ain].
    rewrite Ep, Z.sub_diag. cbn [Z.eqb]. rewrite gret_mret.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _ _ cf1 mat_stable_true HA1p).
    { intros ms <-. rewrite Ep. eapply (gc_w5z RT AF).
      all: first [exact (addr (g_self g)) | exact HA0 | exact HA8 | exact HAh | exact HART | rewrite SP0; exact LOW
                 | exact INA | exact FR | exact STK | exact USPH | exact LOS | exact HAlo | exact Hhead | exact Hzs
                 | exact MI | ul | lia]. }
    intros c2 HA2. exists Σ1.
    destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model cf1) _ c2 HA2) as [HA2' _].
    split; [| split; [exact FRS| split; [cbn [fst]; pose proof (gc_Phi_adv ga (s_ain (g_strm ga)) ltac:(lia));
                                          change (Phi ga) with (Phi gh) in *; lia
                                        | split; [exact SP0
                                        | split; [exact VSH| split; [exact LV|]]]]]].
    2: { cbn [fst]. rewrite owned_advanceA. exact LK. }
    apply (asta_mono RT Σ1 (fun _ => True) _ _ c2 (asta_true RT Σ1 (fun _ => True) _ c2 HA2')).
    intros ms (m2 & v0 & v1 & v2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & -> & STK2 & GH2 & ZP2 & MU2 & WM2 & MI2).
    assert (HinS : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some ga)))).
    { unfold fp_of. cbn [GzContracts.owned gz_allocs map fst snd]. left. rewrite Hself. reflexivity. }
    assert (MU2' : munch ((lo, bv_unsigned (wz (usp + -256))) :: fp_of addr (owned (Some ga))) m1 m2).
    { eapply munch_weaken; [|exact MU2]. intros xq Hxq. destruct Hxq as [_ Hxq].
      pose proof (outside_in _ _ _ _ Hxq HinS) as Hn. unfold GZ_STATE_SIZE in Hn.
      cbn [outside]. split; [lia| exact I]. }
    destruct (Lown c st1 m1 m2 _ _ tp lo Henv0 MU2' WM2 MI2) as [Henv2a Hfr2].
    assert (ART2 : ART RT Σ1 m2).
    { apply (ART_of_munch RT AF Σ1 m1 m2 _ lo HART ltac:(rewrite SP0; exact LOW) MU2 WM2).
      apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
      split; [exact INA| lia]. }
    assert (Herr2 : errno_cellA m2) by (apply (gc_errno_munch1 m1 m2 _ _ Herrno MU2 WM2); lia).
    rewrite <- Ep in ZP2.
    assert (Hrel2 : gz_rel bsegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks m2 A
                      (in_advance put ga)).
    { rewrite <- Hself.
      apply (rel_in_advanceA (fun r => r) m1 m2 ga put nxt inp outp start skip ni no ti to how eof past rst ao pad0
               pad1 p1 p2); [rewrite Hself; exact GH2| exact Hfields| exact Hmem| rewrite Hself; exact Hz| exact Hdisj
                             | exact Hrng| rewrite Hself; exact MU2| exact WM2| rewrite Hself, Ep, Z.sub_diag, <- Ep; exact ZP2
                             | lia]. }
    pose proof Hck as (Edir & Epos & Esk & Eskp & Esz & Hsr).
    assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite <- ESP, <- Ep.
    apply (gcA_post Σ1 (in_advance put ga) 0 st1 m2 w0 w1 w2 v0 v1 v2 e4 e5 e6 e7 w3 w4 w5 w6 F1 fc1);
      [ reflexivity | exact Hfc1 | rewrite owned_advanceA; exact Henv2a | exact Htp | rewrite owned_advanceA; exact Hlive
      | exact Hcl | exact Hcf | rewrite owned_advanceA; exact Hbd
      | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st1 st1 m1 m2 sp (wz (usp + -256)) [] ERRNO_IV Hfr2
                                              ltac:(rewrite ESP1; lia) (fun x H => I)))
      | exact (conj ART2 Herr2) | exact MI2 | exact STK2 | | | exact Hmsg | | | | lia | | | | | | ].
    + split; [split; [cbn [in_advance set_ain set_src set_strm g_self]; rewrite Hself; reflexivity| exact Hrel2]|].
      intros g0 E. injection E as <-. pose proof HgfE as [_ HokE0]. destruct (HokE0 g eq_refl) as (_ & HA0' & HA63').
      split; [exact (gz_ok_advance ga put Hok ltac:(lia))| exact (conj HA0' HA63')].
    + split; [intros Hs0; exfalso; exact (Hsza Hs0)| intros Hdd; exact (proj2 Hfresh Hdd)].
    + unfold out_ok, comp_live; intros (_ & _ & Hdz); exfalso; exact (Hdna Hdz).
    + unfold w_back. split; [cbn [in_advance set_ain set_src set_strm g_mode]; rewrite Emd, Hmode; reflexivity|].
      split; [exact Efd|]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (ck_adv g ga put Hck ltac:(lia))))))).
    + unfold gz_used. cbn [in_advance set_ain set_src set_strm g_x g_seek g_skip]. rewrite Epos, Esk, Eskp. reflexivity.
    + intros Hg. exact (Esz Hg).
    + exact Epos.
    + exact Edir.
    + intros _. reflexivity.
    + unfold in_advance. cbn [set_ain set_src set_strm g_strm s_ain]. lia.
    + intros Hg0. right. exact (Hs8 Hg0).
Qed.

(** ** The compressing path *)

(** The compressing loop's registers (zlib 1.4, PGzcompWB's lregs): s1 = strm, s2 = next_out's shadow, s3 = 2^31,
    s4 = x.next's shadow, s5 = fd's shadow, s6 = &next_out, s7 = 2^31 - 1, s8 = &x.next; s0 is [x3] (&size, the
    write-out's next_out, the round's [have]); s9 / s10 / s11 by the place: [bregs] leaves them free (the buffer
    test's entry), [lregs] is the loop's (flush, &avail_out and its shadow), [iregs] the inner write loop's (errno's
    shadow, x.next, &errno; s0 = next_out). *)
(* B (PGzcompWB's lregs): s0 = x.next's shadow, s2 = 2^31, s4 = the shadow base, s5 = fd's shadow, s6 = next_out's
   shadow, s7 = &x.next, s9 = &next_out; [x3] is s3, [x9] / [x10] / [x11] are s8 / s10 / s11. *)
Local Notation bregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x9 x10 x11 t3 t4 t5 t6 :=
  (mkR rr (wz (bv_unsigned sp + -256)) gp tp t0 t1 t2 (wz ((A + 8) ≫ 3 + SHB)) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz 2147483648) x3 (wz SHB) (wz ((A + 28) ≫ 3 + SHB)) (wz ((A + 160) ≫ 3 + SHB))
       (wz (A + 8)) x9 (wz (A + 160)) x10 x11 t3 t4 t5 t6).
Local Notation lregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 t3 t4 t5 t6 :=
  (bregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 (wz flush) (wz (A + 168)) (wz ((A + 168) ≫ 3 + SHB)) t3 t4 t5 t6).
Local Notation iregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 no nx t3 t4 t5 t6 :=
  (bregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz no) (wz (788878 + SHB)) (wz nx) (wz 6311028) t3 t4 t5 t6).

(** The loop's frame (PGzcompWB's lframe at this call): [l0] .. [l3] the four granule ends the set-up stores, [b48]
    slot 48's bytes (the errno granule end, stored at each write-out). *)
Definition gc_frL (l0 l1 l2 l3 : word) (b48 : list byte) : list cell :=
  (* B (PGzcompWB's lframe): [b48] is slot 0's bytes, [l0] .. [l3] the check constants at 8 .. 32, 120 = 2^31 - 1 *)
  gc_frameL b48 l0 l1 l2 l3 (wz ((A + 104) ≫ 3 + SHB)) (wz (A + 104)) (wz ((A + 56) ≫ 3 + SHB)) (wz (A + 56))
            (wz ((A + 40) ≫ 3 + SHB)) (wz (A + 40)) (wz ((A + 168) ≫ 3 + SHB)) (wz (A + 168)) (gzw flush)
            (wz A) (wz 2147483647) (wz (A + 28)) (wz ((A + 76) ≫ 3 + SHB)) (wz (A + 76))
            s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra.

(** A stretch that writes only gz_comp's own frame (the write-out's errno granule end, PGzcompWB's gc_w10w):
    [gcI] at the frame's new cells. *)
Lemma gcI_frame : forall (fl : bool -> bool) (Σc : rts RT) (fr fr' : list cell) (gh : G) (st : St) (mm m' : mem)
    (need : Z),
  gcI fl Σc fr gh st mm need -> munch [(bv_unsigned sp - 256, bv_unsigned sp)] mm m' -> wmono bsegs mm m' ->
  mem_inv bsegs m' -> rw_cells bsegs m' (bv_unsigned sp + -256) fr' -> cells_size fr' = 256%nat ->
  gcI fl Σc fr' gh st m' need.
Proof.
  intros fl Σc fr fr' gh st mm m' need Hgi MU1 WM1 MI1 FR1 Hfrsz1.
  destruct Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                   & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hai & _).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as STKf. rewrite Hfrsz in STKf.
  replace (usp + -256 + Z.of_nat 256) with usp in STKf by lia.
  assert (HenvSP : env c st mm (owned (Some gh)) sp tp lo).
  { apply (Lpop c st mm _ sp (wz (usp + -256)) tp lo sE mE (owned (Some g)) Henv0 HenvE0); [rewrite ESP1; lia|].
    rewrite ESP1. exact STKf. }
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some gh))) mm m').
  { eapply munch_weaken; [| exact MU1]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. ul. }
  assert (Henv1 : env c st m' (owned (Some gh)) (wz (usp + -256)) tp lo).
  { apply (Lpush c st mm m' (owned (Some gh)) sp (wz (usp + -256)) tp lo HenvSP); [rewrite ESP1; ul| exact MU1'
                                                                                     | exact WM1| exact MI1]. }
  pose proof (Lloc c st mm m' sp ERRNO_IV (usp - 256) MU1 WM1 ltac:(do 3 eexists; split; [exact HenvSP| ul])) as Fr1.
  assert (ART1 : ART RT Σc m').
  { apply (ART_of_munch RT AF Σc mm m' _ lo HART ltac:(rewrite SP0; exact LOW) MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. ul. }
  assert (Hab : forall x : word, usp <= bv_unsigned x -> m' x = mm x).
  { intros x Hx. apply MU1. cbn [outside]. split; [lia| exact I]. }
  assert (HK1 : keeps bsegs (gz_fp addr dblocks iblocks gh) mm m').
  { apply (munch_keeps bsegs [(usp - 256, usp)] _ mm m' MU1 WM1). intros x Hx.
    pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HB.
    destruct (Z_lt_le_dec x lo) as [Hl|Hl].
    - cbn [outside]. split; [ul| exact I].
    - exfalso. apply Hx. exact (gc_outside_above _ x lo HB Hl). }
  assert (Hag1 : agree_on mm m' (A + GZ_OFF_STRM) 8).
  { apply (gc_agree_munch mm m' (usp - 256) usp _ _ MU1). right. unfold GZ_OFF_STRM. ul. }
  split; [exact Hck|]. split; [exact Hself|].
  split; [exact (conj Henv1 (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd)))))|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr1)|].
  split; [exact FR1|]. split; [exact Hfrsz1|]. split; [exact Efd|]. split; [exact Emd|].
  split.
  { rewrite <- Hself. apply (gz_rel_keepA fl mm m' gh); [rewrite Hself; exact Hrel| lia| exact HK1|].
    rewrite Hself. exact (user_keep_premise mm m' sp A gh Hus Hab). }
  split; [exact Hok|]. split; [exact Hfresh|]. split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hain31|].
  split; [exact (user_src_agree mm m' sp A gh Hus Hag1)|].
  split; [exact (gc_sub_agree mm m' gh Hsub Hag1)|].
  split; [split; [exact ART1| apply (gc_errno_munch1 mm m' _ _ Herrno MU1 WM1); right; unfold TP_A; ul]|].
  split; [exact FRS|]. split; [exact SP0|]. split; [exact VSH|]. split; [exact CR|]. split; [exact LV| exact LK].
Qed.

(** The compressing loop's credit still to cover: the pending input at [C] a byte with deflate's [psi] on it (1.4:
    the pending seek's part of the potential is not gz_comp's, GzCreditA's N forms).  A deflate call's charge and
    refund keep it exact. *)
Definition gc_psi (gh : G) : Z := match s_z (g_strm gh) with ZDef d => psi d (s_ain (g_strm gh)) flush | _ => 0 end.
Definition gc_needL (gh : G) : Z := C * s_ain (g_strm gh) + gc_psi gh.

(** With nothing pending it covers the potential (the refund). *)
Lemma gc_needL_exit : forall gh : G, s_ain (g_strm gh) = 0 -> Phi gh <= gc_needL gh.
Proof.
  intros gh Ha. unfold gc_needL, gc_psi, gz_PhiN, gz_ind, gz_phi. rewrite Ha.
  change (0 =? 0) with true. cbv iota.
  destruct (s_z (g_strm gh)) as [|d|i]; [nia| pose proof (Hpsi_lo d 0 flush); nia| nia].
Qed.

Lemma gc_needL_nn : forall gh : G, gz_ok gh -> 0 <= gc_needL gh.
Proof.
  intros gh Hok. pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & _ & _ & Hai & _).
  unfold gc_needL, gc_psi.
  destruct (s_z (g_strm gh)) as [|d|i];
    try (pose proof (Hpsi_lo d (s_ain (g_strm gh)) flush); pose proof (Hphi d)); nia.
Qed.

(** The compressing loop's invariant: [gcI] with the stream's flag [bb] (true unless a Z_FINISH call finished the
    stream, and then nothing is pending), no reset pending, buffers allocated. *)
Definition gcL (Σc : rts RT) (frf : list byte -> list cell) (gh : G) (st : St) (mm : mem) : Prop :=
  exists (bb : bool) (b48 : list byte), gcI (fun r => r && bb) Σc (frf b48) gh st mm (gc_needL gh)
    /\ g_reset gh = 0 /\ (flush <> Z_FINISH -> bb = true) /\ (bb = false -> s_ain (g_strm gh) = 0)
    /\ comp_live gh /\ (g_size g = 0 -> 8 <= g_size gh).

(** What follows gz_dloop in gz_comp. *)
Definition gc_KD (x : G * Z) : @M St (G * Z)%type :=
  match x with (g2, r2) =>
    if r2 =? -1 then gret gops (g2, -1) else gret gops (if flush =? Z_FINISH then set_reset 1 g2 else g2, 0) end.

(** The loop's exit at [GZC_EX] with nothing pending: return 0, and reset = 1 after Z_FINISH (a new member next
    time). *)
Lemma gcA_exit : forall (Σc : rts RT) (PMb : Model -> Prop) (mob : Model) (gh : G) (st : St) (mm : mem)
    (l0 l1 l2 l3 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config),
  fdfs_only PMb -> mat_stable PMb -> frm0 fc ->
  ASTA RT Σc (pin PMb mob) (eq (MS (lregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 t3 t4 t5 t6)
                                   F (wz GZC_EX) fc None mm (seg_rom bsegs))) cf ->
  gcL Σc (gc_frL l0 l1 l2 l3) gh st mm -> s_ain (g_strm gh) = 0 ->
  implMA (gc_KD (gh, 0)) st gc_Q cf.
Proof.
  intros Σc PMb mob gh st mm l0 l1 l2 l3 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 t3 t4 t5 t6 F fc cf Hfd Hms Hfc HA
         (bb & b48 & Hgi & Hrz & Hbf & Hba & Hcl0 & Hs8) Ha0.
  destruct Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                   & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  pose proof Hcl0 as (Hsz & Hmw & Hd0).
  pose proof Hck as (Edir & Epos & Esk & Eskp & Esz & Hsr).
  pose proof HgfE as [_ HokE0]. destruct (HokE0 g eq_refl) as (_ & HA0' & HA63').
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive. specialize (Hlive (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hlive. rewrite Hself in Hlive. exact Hlive. }
  unfold gc_frL in FR. rewrite gzw_wz in FR.
  cbv beta iota delta [gc_KD]. change (0 =? -1) with false. cbv iota. rewrite gret_mret.
  destruct (Z.eq_dec flush Z_FINISH) as [Hf4|Hf4].
  - (* Z_FINISH: reset = 1, the stream's flag drops *)
    rewrite (proj2 (Z.eqb_eq _ _) Hf4).
    pose proof Hrel as Hrel'.
    destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                       p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    rewrite Hf4 in FR. rewrite Hf4 in HA.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σc PMb mob _ _ cf Hms HA).
    { intros ms <-. eapply gc_w16f.
      all: first [exact AF | exact HA0 | exact HA8 | exact HAh | exact HART | rewrite SP0; exact LOW | exact INA
                 | exact FR | exact STK | exact Hhead | exact MI | ul | lia]. }
    intros c2 HA2. exists Σc.
    destruct (asta_unpin RT Σc PMb mob _ c2 HA2) as [HA2' _].
    split; [| split; [exact FRS| split; [cbn [fst]; pose proof (gc_needL_exit gh Ha0) as Hn;
                                          change (Phi (set_reset 1 gh)) with (Phi gh); lia
                                        | split; [exact SP0| split; [exact VSH| split; [exact LV|]]]]]].
    2: { cbn [fst]. rewrite owned_reset. exact LK. }
    apply (asta_mono RT Σc (fun _ => True) _ _ c2 (asta_true RT Σc PMb _ c2 HA2')).
    intros ms (m2 & a1' & a2' & t0' & t1' & t2' & t3' & t4' & t5' & t6' & -> & STK2 & GH2 & MU2 & WM2 & MI2).
    assert (HinS : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some gh)))).
    { unfold fp_of. cbn [GzContracts.owned gz_allocs map fst snd]. left. rewrite Hself. reflexivity. }
    assert (MU2' : munch ((lo, bv_unsigned (wz (usp + -256))) :: fp_of addr (owned (Some gh))) mm m2).
    { eapply munch_weaken; [|exact MU2]. intros xq Hxq. destruct Hxq as [_ Hxq].
      pose proof (outside_in _ _ _ _ Hxq HinS) as Hn. unfold GZ_STATE_SIZE in Hn.
      cbn [outside]. split; [lia| exact I]. }
    destruct (Lown c st mm m2 _ _ tp lo Henv0 MU2' WM2 MI2) as [Henv2a Hfr2].
    assert (ART2 : ART RT Σc m2).
    { apply (ART_of_munch RT AF Σc mm m2 _ lo HART ltac:(rewrite SP0; exact LOW) MU2 WM2).
      apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
      split; [exact INA| lia]. }
    assert (Herr2 : errno_cellA m2).
    { pose proof (gc_errno_far Σc mm A 248 HART INA) as Hfar.
      apply (gc_errno_munch1 mm m2 _ _ Herrno MU2 WM2). lia. }
    assert (Hz2 : gz_zstate bsegs (fun r => zrd r) zri d_tin d_tout i_tin i_tout mm (A + GZ_OFF_STRM)
                    (set_reset 1 gh) ti to).
    { unfold gz_zstate in Hz |- *. rewrite (gz_live_write (set_reset 1 gh) Emd). cbn [set_reset g_strm g_reset].
      destruct (s_z (g_strm gh)) as [|d|i]; [exact Hz| |exact Hz].
      destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      cbv beta in Hzr |- *. rewrite (gz_live_write gh Emd), Hrz in Hzr.
      destruct bb; [exact (Hzrd_weak _ _ _ Hzr)| exact Hzr]. }
    assert (Hzs2 : rw_cells bsegs m2 (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm gh)) ti no ao to p1 p2)).
    { apply (gc_cells_munch mm m2 A (A + 136) _ _ Hzs MU2). left. unfold GZ_OFF_STRM. lia. }
    assert (Hrel2 : gz_rel bsegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks m2 A
                      (set_reset 1 gh)).
    { rewrite <- Hself.
      apply (rel_hz addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri (fun r => r) A (A + 136) mm m2 gh
               (set_reset 1 gh) nxt inp outp start skip ni no ti to how eof past rst ao nxt start skip no how eof past 1
               ao pad0 pad1 p1 p2); try reflexivity.
      - exact Hfields.
      - exact Hmem.
      - rewrite Hself. exact Hz2.
      - exact Hdisj.
      - exact Hrng.
      - exact MU2.
      - exact WM2.
      - rewrite Hself. lia.
      - rewrite Hself. lia.
      - rewrite Hself. exact GH2.
      - rewrite Hself. exact Hzs2.
      - destruct Hfields as (Hf1 & Hf2' & Hf3 & Hf4' & Hf5 & Hf6 & Hf7 & Hf8).
        split; [exact Hf1|]. split; [exact Hf2'|]. split; [exact Hf3|]. split; [exact Hf4'|].
        split; [intros Hm; split; [reflexivity| exact (proj2 (Hf5 Hm))]|]. split; [exact Hf6|].
        split; [exact Hf7| exact Hf8]. }
    rewrite <- ESP.
    apply (gcA_post Σc (set_reset 1 gh) 0 st m2 t0' t1' t2' a1' a2' a3 a4 a5 a6 a7 t3' t4' t5' t6' F fc);
      [ reflexivity | exact Hfc | rewrite owned_reset; exact Henv2a | exact Htp | rewrite owned_reset; exact Hlive
      | exact Hcl | exact Hcf | rewrite owned_reset; exact Hbd
      | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st mm m2 sp (wz (usp + -256)) [] ERRNO_IV Hfr2
                                              ltac:(rewrite ESP1; lia) (fun x H => I)))
      | exact (conj ART2 Herr2) | exact MI2 | exact STK2 | | exact Hfresh | exact Hmsg | exact Hout | | | lia | exact Esz
      | exact Epos | exact Edir | intros _; reflexivity | exact Ha0 | intros Hg0; right; exact (Hs8 Hg0) ].
    + split; [split; [cbn [set_reset g_self]; rewrite Hself; reflexivity| exact Hrel2]|].
      intros g0 E. injection E as <-.
      split; [exact (gz_ok_reset gh 1 Hok ltac:(unfold in_int; lia))| exact (conj HA0' HA63')].
    + unfold w_back. split; [cbn [set_reset g_mode]; rewrite Emd, Hmode; reflexivity|].
      split; [exact Efd| exact Hsr].
    + unfold gz_used. cbn [set_reset g_x g_seek g_skip]. rewrite Epos, Esk, Eskp. reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) Hf4).
    specialize (Hbf Hf4). subst bb.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σc PMb mob _ _ cf Hms HA).
    { intros ms <-. eapply gc_w16n.
      all: first [exact FR | exact STK | exact MI | ul | lia | unfold Z_BLOCK, Z_FINISH in *; lia]. }
    intros c2 HA2. exists Σc.
    destruct (asta_unpin RT Σc PMb mob _ c2 HA2) as [HA2' _].
    split; [| split; [exact FRS| split; [cbn [fst]; pose proof (gc_needL_exit gh Ha0); lia
                                        | split; [exact SP0| split; [exact VSH| split; [exact LV| cbn [fst]; exact LK]]]]]].
    apply (asta_mono RT Σc (fun _ => True) _ _ c2 (asta_true RT Σc PMb _ c2 HA2')).
    intros ms (a1' & a2' & t0' & t1' & t2' & t3' & t4' & t5' & t6' & -> & STK2).
    rewrite <- ESP.
    apply (gcA_post Σc gh 0 st mm t0' t1' t2' a1' a2' a3 a4 a5 a6 a7 t3' t4' t5' t6' F fc);
      [ reflexivity | exact Hfc | exact Henv0 | exact Htp | exact Hlive | exact Hcl | exact Hcf | exact Hbd | exact Hfr
      | exact (conj HART Herrno) | exact MI | exact STK2 | | exact Hfresh | exact Hmsg | exact Hout | | | lia | exact Esz
      | exact Epos | exact Edir | intros _; reflexivity | exact Ha0 | intros Hg0; right; exact (Hs8 Hg0) ].
    + split; [split; [rewrite Hself; reflexivity|]|].
      * apply (gc_rel_fl (fun r => r && true) (fun r => r) mm A gh Hrel). intros S d Hzr.
        rewrite andb_true_r in Hzr. exact Hzr.
      * intros g0 E. injection E as <-. split; [exact Hok| exact (conj HA0' HA63')].
    + unfold w_back. split; [rewrite Emd, Hmode; reflexivity|]. split; [exact Efd| exact Hsr].
    + unfold gz_used. rewrite Epos, Esk, Eskp. reflexivity.
Qed.

(** The write-out's inner loop ([gz_wloop]) from its head at [GZC_IW] with x.next < next_out: each round's write
    of [out] from x.next (at most 2^30 bytes) and x.next's advance, by induction on the fuel; the continuation
    takes the buffer test at [GZC_BT] with [out] written up to next_out. *)
Lemma gcA_wl : forall (n : nat) (Σc : rts RT) (PMb : Model -> Prop) (mob : Model) (gh : G) (st : St) (mm : mem)
    (po : ptr) (l0 l1 l2 l3 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config) (Qw : G * Z -> St -> config -> Prop),
  fdfs_only PMb -> mat_stable PMb -> frm0 fc ->
  ASTA RT Σc (pin PMb mob) (eq (MS (iregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (addr po + s_nout (g_strm gh))
                                          (addr po + x_next (g_x gh)) t3 t4 t5 t6)
                                   F (wz GZC_IW) fc None mm (seg_rom bsegs))) cf ->
  gcL Σc (gc_frL l0 l1 l2 l3) gh st mm -> b_ptr (g_out gh) = Some po -> x_next (g_x gh) < s_nout (g_strm gh) ->
  (forall (Σ1 : rts RT) (st1 : St) (m1 : mem) (rr1 u0 u1 u2 e0 e1 e2 e3 e4 e5 e6 e7 y0 y9 y10 y11 u3 u4 u5 u6 : word)
          (F1 : bvmap 5 word) (fc1 : bv 32) (cf1 : config),
     frm0 fc1 ->
     ASTA RT Σ1 (fun _ => True) (eq (MS (bregs rr1 u0 u1 u2 e0 e1 e2 e3 e4 e5 e6 e7 y0 y9 y10 y11 u3 u4 u5 u6)
                                        F1 (wz GZC_BT) fc1 None m1 (seg_rom bsegs))) cf1 ->
     gcL Σ1 (gc_frL l0 l1 l2 l3) (set_xnext (s_nout (g_strm gh)) (set_again 0 gh)) st1 m1 ->
     Qw (set_xnext (s_nout (g_strm gh)) (set_again 0 gh), 0) st1 cf1) ->
  implMA (gz_wloop gops n gh) st Qw cf.
Proof.
  induction n as [|n IH]; intros Σc PMb mob gh st mm po l0 l1 l2 l3 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
                          cf Qw Hfd Hms Hfc HA HgL Hpo Hlt HKw.
  { cbn [gz_wloop]. rewrite gunr_munr. apply implMA_unr. }
  destruct HgL as (bb & b48 & HgiE & Hrz & Hbf & Hba & Hcl0E & Hs8).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _ & S3 & _ & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  cbn [gz_wloop]. cbv zeta. rewrite (proj2 (Z.ltb_lt _ _) Hlt). rewrite gbind_mbind.
  set (xn := x_next (g_x gh)) in *. set (nout := s_nout (g_strm gh)) in *.
  set (put := Z.min (nout - xn) GZ_MAXPUT).
  assert (Hput : 0 < put <= GZ_MAXPUT /\ xn + put <= nout) by (subst put; unfold GZ_MAXPUT; lia).
  (* errno = 0 (the client's cell) *)
  pose proof HgiE as (_ & _ & (HenvX & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (HARTX & (ev & ERX)) & _
                      & SP0X & _).
  pose proof (Lmi _ _ _ _ _ _ _ HenvX) as MIX.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gc_w11e RT AF).
    all: first [exact (addr (g_self g)) | exact HA0 | exact HA8 | exact HAh | exact HARTX | rewrite SP0X; exact LOW
               | exact ERX | exact MIX]. }
  intros c0 HA0x.
  destruct (ASTA_unpack RT Σc _ _ c0 HA0x) as (ms0 & (m0 & a0' & -> & ER0 & MU0 & WM0 & MI0) & HA0'). clear HA0x.
  pose proof (gcI_errno (fun r => r && bb) Σc _ gh st mm m0 (gc_needL gh) HgiE MU0 WM0 MI0 (gc_errno_intro _ _ ER0))
    as Hgi0.
  (* again = 0, then to write(fd, out + x.next, put) *)
  pose proof Hgi0 as (_ & Hself0 & (Henv00 & _ & Hlive0 & _) & _ & FR0 & _ & _ & _ & Hrel0 & Hok0 & _ & _ & HoutX & _ & _
                      & _ & (HART0 & _) & _ & SP00 & _).
  pose proof Hok0 as (_ & _ & _ & _ & Hfdr0 & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv00) as MI00.
  assert (INA0 : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive0. specialize (Hlive0 (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hlive0. rewrite Hself0 in Hlive0. exact Hlive0. }
  destruct Hrel0 as (nxt0 & inp0 & outp0 & start0 & skip0 & ni0 & no0 & ti0 & to0 & how0 & eof0 & past0 & rst0 & ao0 & pad00
                     & pad10 & p10 & p20 & Hhead0 & Hzs0 & Hfields0 & Hmem0 & Hz0 & Hdisj0 & Hrng0).
  destruct (gc_out_fields gh po nxt0 inp0 outp0 start0 skip0 ni0 no0 how0 eof0 past0 rst0 ao0 Hfields0 Hcl0E Hpo)
    as (Eoutp0 & Enxt0 & Eno0 & Eao0). subst outp0 nxt0 no0 ao0.
  assert (Hpo_rng0 : 0 < addr po /\ addr po + zlen (b_data (g_out gh)) < 2 ^ 63).
  { assert (Hino0 : In (po, zlen (b_data (g_out gh))) (owned (Some gh))).
    { cbn [GzContracts.owned gz_allocs]. right. apply in_owned_out; [exact (proj1 Hcl0E)| exact Hpo]. }
    assert (Hin : In (addr po, addr po + zlen (b_data (g_out gh))) (gz_fp addr dblocks iblocks gh)).
    { change (gz_fp addr dblocks iblocks gh) with (fp_of addr (owned (Some gh))).
      exact (in_fp addr _ (po, zlen (b_data (g_out gh))) Hino0). }
    pose proof Hrng0 as Hr. rewrite Forall_forall in Hr. specialize (Hr _ Hin). cbn [fst snd] in Hr. lia. }
  assert (Hol0 : zlen (b_data (g_out gh)) = g_size gh).
  { pose proof Hok0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hol' & _).
    pose proof Hcl0E as (Hsz0 & Hmw0 & Hd00).
    rewrite (Hol' (conj Hsz0 (or_intror Hd00))). rewrite Hmw0. cbn. lia. }
  destruct (HoutX Hcl0E) as (Hxn0 & Hao00 & Hnao0).
  pose proof Hzs0 as Hzs0w. unfold GZ_OFF_STRM in Hzs0w.
  pose proof FR0 as FR0w. unfold gc_frL in FR0w. rewrite gzw_wz in FR0w.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ c0 Hms HA0').
  { intros ms <-. eapply (gc_w11 RT AF).
    all: first [exact HA0 | exact HA8 | exact HAh | exact HART0 | rewrite SP00; exact LOW | exact INA0 | exact FR0w
               | exact Hhead0 | exact Hzs0w | exact MI00 | exact USPH | exact LOS | exact HAlo
               | unfold in_int in Hfdr0; lia | ul | lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σc _ _ c1 HA1x)
    as (ms1 & (m1 & u0 & u1 & u2 & u3 & u4 & u5 & u6 & -> & FR1w & GH1 & ZS1 & MU1 & WM1 & MI1) & HA1). clear HA1x.
  pose proof (gcI_again (fun r => r && bb) Σc _ gh st m0 m1 (gc_needL gh) (addr po + xn) inp0 (addr po) start0 skip0 ni0
                (addr po + nout) ti0 to0 how0 eof0 past0 rst0 (s_aout (g_strm gh)) pad00 pad10 p10 p20 Hgi0 Hhead0 Hzs0
                Hfields0 Hmem0 Hz0 GH1 MU1 WM1 MI1) as Hgi.
  set (ga := set_again 0 gh) in *.
  assert (Hcl0 : comp_live ga) by exact Hcl0E.
  assert (Hpoa : b_ptr (g_out ga) = Some po) by exact Hpo.
  (* the call, on the handle [ga] at [m1] *)
  destruct Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                   & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hcl0 as (Hsz & Hmw & Hd0).
  pose proof Hok as (_ & Hnext & _ & _ & Hfdr & Hsz31 & _).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hol' & _).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hai & _).
  destruct (Hout Hcl0) as (Hxn & Hao0 & Hnao).
  change (x_next (g_x ga)) with xn in Hxn. change (s_nout (g_strm ga)) with nout in Hxn, Hnao.
  pose proof (gc_needL_nn ga Hok) as Hneed. change (gc_needL ga) with (gc_needL gh) in Hneed.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive. specialize (Hlive (g_self ga, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hlive. rewrite Hself in Hlive. exact Hlive. }
  assert (HinS : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some ga)))).
  { unfold fp_of. cbn [GzContracts.owned gz_allocs map fst snd]. left. rewrite Hself. reflexivity. }
  assert (Hino : In (po, zlen (b_data (g_out ga))) (owned (Some ga))).
  { cbn [GzContracts.owned gz_allocs]. right. apply in_owned_out; [exact Hsz| exact Hpoa]. }
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (gc_out_fields ga po nxt inp outp start skip ni no how eof past rst ao Hfields Hcl0 Hpoa)
    as (Eoutp & Enxt & Eno & Eao). subst outp nxt no ao.
  assert (Hol : zlen (b_data (g_out ga)) = g_size ga).
  { rewrite (Hol' (conj Hsz (or_intror Hd0))). rewrite Hmw. cbn. lia. }
  assert (Hpo_rng : 0 < addr po /\ addr po + g_size ga < 2 ^ 63).
  { assert (Hin : In (addr po, addr po + zlen (b_data (g_out ga))) (gz_fp addr dblocks iblocks ga)).
    { change (gz_fp addr dblocks iblocks ga) with (fp_of addr (owned (Some ga))).
      exact (in_fp addr _ (po, zlen (b_data (g_out ga))) Hino). }
    pose proof Hrng as Hr. rewrite Forall_forall in Hr. specialize (Hr _ Hin). cbn [fst snd] in Hr. lia. }
  change (g_fd (set_again 0 gh)) with (g_fd ga). change (b_data (g_out (set_again 0 gh))) with (b_data (g_out ga)).
  apply (implMA_bindK nstep Hnobs).
  assert (Hlen : zlen (lsub (b_data (g_out ga)) xn put) = put).
  { unfold zlen, lsub in *. rewrite length_firstn, length_skipn. lia. }
  pose proof (WRA (owned (Some ga)) (g_fd ga) (addr po + xn) (lsub (b_data (g_out ga)) xn put) Hfdr
                ltac:(rewrite Hlen; lia)) as WC.
  unfold call_contract_A in WC. rewrite Hcpcw in WC.
  eapply implMA_mono.
  { eapply WC. 15: exact HA1.
    - exact (conj Henv0 (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
    - cbv beta. split; [rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr Hwr)|].
      split.
      { pose proof Hmem as (_ & Hou & _). apply bytes_at_lsub; [| lia| lia| lia].
        exact (proj1 (Hou (conj Hsz (or_intror Hd0)))). }
      split; [rewrite gzw_wz; reflexivity|]. split; [reflexivity|].
      split; [rewrite Hlen; f_equal; subst put; unfold GZ_MAXPUT; lia|].
      left. exists po, (zlen (b_data (g_out ga))). split; [exact Hino| rewrite Hlen; lia].
    - rewrite Hlen. apply Forall_cons; [| apply Forall_nil]. intros Hput0.
      rewrite Forall_forall in Hlive. pose proof (Hlive _ Hino) as IN. cbn [fst snd] in IN.
      pose proof (proj2 (af_acc_live RT AF Σc m1 (addr po) (zlen (b_data (g_out ga))) HART IN)) as Hacc.
      split.
      + unfold acc in *. intros i Hi. specialize (Hacc (xn + i) ltac:(lia)).
        replace (addr po + (xn + i)) with (addr po + xn + i) in Hacc by lia. exact Hacc.
      + left. exists (addr po), (zlen (b_data (g_out ga))). split; [exact IN| lia].
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP0; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σc VSH). lia.
    - rewrite FRS. lia.
    - lia.
    - lia. }
  intros r st1 cf1 (Σ1 & HCa & FRS1 & CR1 & SP1 & VS1 & LV1 & LK1). cbv beta in LK1 |- *.
  destruct (ASTA_unpack RT Σ1 _ _ cf1 HCa) as (ms' & (Hpost & Haft) & HC'). clear HCa.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & HR2).
  destruct HR2 as [-> Ee0]. rewrite Hlen in Ee0. subst e0.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2).
  rewrite ret_pc_even in HC' by (unfold GZC_IR; lia).
  pose proof (asta_pin RT Σ1 _ _ cf1 HC') as HC'p.
  cbv beta in Henv2. pose proof Henv2 as (Henv2e & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  assert (INA2 : In (A, 248) (rt_live RT Σ1)).
  { pose proof Hlive2 as Hl2. rewrite Forall_forall in Hl2.
    specialize (Hl2 (g_self ga, GZ_STATE_SIZE) ltac:(left; reflexivity)). cbn [fst snd] in Hl2. rewrite Hself in Hl2. exact Hl2. }
  assert (Hab : forall x : word, usp <= bv_unsigned x -> m2 x = m1 x).
  { intros x Hx. apply (Labove c st st1 m1 m2 (wz (usp + -256)) [] x Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (Hag : agree_on m1 m2 (A + GZ_OFF_STRM) 8).
  { eapply keeps_agree_iv; [exact Hk2| exact HinS| unfold GZ_OFF_STRM; lia| unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia]. }
  assert (Hrel2 : gz_rel bsegs addr (fun r => zrd (r && bb)) zri d_tin d_tout i_tin i_tout dblocks iblocks m2 A ga).
  { rewrite <- Hself. apply (gz_rel_keepA (fun r => r && bb) m1 m2 ga); [rewrite Hself; exact Hrel| lia| exact Hk2|].
    rewrite Hself. exact (user_keep_premise m1 m2 sp A ga Hus Hab). }
  assert (FR2 : rw_cells bsegs m2 (usp + -256) (gc_frL l0 l1 l2 l3 b48)).
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st1 m1 m2 (wz (usp + -256)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  pose proof (Lmono c st st1 m1 m2 sp (wz (usp + -256)) [] ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun x H => I)) as Fr2.
  pose proof (user_src_agree m1 m2 sp A ga Hus Hag) as Hus2.
  pose proof (gc_sub_agree m1 m2 ga Hsub Hag) as Hsub2.
  pose proof (gc_errno_frame _ _ _ _ _ _ Hfr2 Herrno) as Herr2.
  pose proof (gc_errno_far Σ1 m2 A 248 ART2 INA2) as Hfar2.
  clear Hhead Hzs Hmem Hz.
  pose proof Hrel2 as Hrel2'.
  destruct Hrel2' as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 &
                      pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
  destruct (gc_out_fields ga po nxt2 inp2 outp2 start2 skip2 ni2 no2 how2 eof2 past2 rst2 ao2 Hfields2 Hcl0 Hpoa)
    as (Eoutp2 & Enxt2 & Eno2 & Eao2). subst outp2 nxt2 no2 ao2.
  change (x_next (g_x ga)) with xn in Hhead2. change (s_nout (g_strm ga)) with nout in Hzs2.
  unfold GZ_OFF_STRM in Hzs2.
  (* the handle is set_xnext (x.next + put) after the x.next store *)
  assert (GL3 : forall m3,
             rw_cells bsegs m3 A (head_cells addr ga (addr po + xn + put) inp2 (addr po) start2 skip2 how2 eof2 past2 rst2
                                             pad02 pad12) ->
             munch [(A, A + 136)] m2 m3 -> wmono bsegs m2 m3 -> mem_inv bsegs m3 ->
             gcL Σ1 (gc_frL l0 l1 l2 l3) (set_xnext (xn + put) ga) st1 m3).
  { intros m3 GH3 MU3 WM3 MI3.
    assert (MU3' : munch ((lo, bv_unsigned (wz (usp + -256))) :: fp_of addr (owned (Some ga))) m2 m3).
    { eapply munch_weaken; [|exact MU3]. intros xq Hxq. destruct Hxq as [_ Hxq].
      pose proof (outside_in _ _ _ _ Hxq HinS) as Hn. unfold GZ_STATE_SIZE in Hn.
      cbn [outside]. split; [lia| exact I]. }
    destruct (Lown c st1 m2 m3 _ _ tp lo Henv2e MU3' WM3 MI3) as [Henv3 Hfr3].
    assert (ART3 : ART RT Σ1 m3).
    { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 ltac:(rewrite SP1, SP0; exact LOW) MU3 WM3).
      apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
      split; [exact INA2| lia]. }
    assert (ZS3 : rw_cells bsegs m3 (A + 136) (zs_head ni2 (s_ain (g_strm ga)) ti2 (addr po + nout)
                                                       (s_aout (g_strm ga)) to2 p12 p22)).
    { apply (gc_cells_munch m2 m3 A (A + 136) _ _ Hzs2 MU3). left. lia. }
    assert (Hag3 : agree_on m2 m3 (A + GZ_OFF_STRM) 8).
    { apply (gc_agree_munch m2 m3 A (A + 136) _ _ MU3). left. unfold GZ_OFF_STRM. lia. }
    assert (Hrel3 : gz_rel bsegs addr (fun r => zrd (r && bb)) zri d_tin d_tout i_tin i_tout dblocks iblocks m3 A
                      (set_xnext (xn + put) ga)).
    { rewrite <- Hself.
      apply (rel_hz addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri (fun r => r && bb) A (A + 136) m2
               m3 ga (set_xnext (xn + put) ga) (addr po + xn) inp2 (addr po) start2 skip2 ni2 (addr po + nout) ti2 to2
               how2 eof2 past2 rst2 (s_aout (g_strm ga)) (addr po + xn + put) start2 skip2 (addr po + nout) how2 eof2
               past2 rst2 (s_aout (g_strm ga)) pad02 pad12 p12 p22); try reflexivity.
      - exact Hfields2.
      - exact Hmem2.
      - rewrite Hself. exact Hz2.
      - exact Hdisj2.
      - exact Hrng2.
      - exact MU3.
      - exact WM3.
      - rewrite Hself. lia.
      - rewrite Hself. lia.
      - rewrite Hself. exact GH3.
      - rewrite Hself. exact ZS3.
      - destruct Hfields2 as (Hf1 & Hf2' & Hf3 & Hf4' & Hf5 & Hf6 & Hf7 & Hf8).
        split; [exact Hf1|]. split; [exact Hf2'|]. split; [intros _ _; cbn [set_xnext set_x g_x x_next]; lia|].
        split; [exact Hf4'|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
    exists bb, b48. split; [| split; [exact Hrz| split; [exact Hbf| split; [exact Hba| split; [exact Hcl0| exact Hs8]]]]].
    split; [apply (ck_same g ga); [exact Hck| reflexivity ..]|]. split; [exact Hself|].
    split; [split; [rewrite owned_xnext; exact Henv3|]; split; [exact Htp2|];
            split; [rewrite owned_xnext; exact Hlive2|]; split; [exact Hcl2|]; split; [exact Hcf2|];
            rewrite owned_xnext; exact Hbd2|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Ltrans _ _ _ _ _ _ _ _ _ Fr2
                     (Lmono c st1 st1 m2 m3 sp (wz (usp + -256)) [] ERRNO_IV Hfr3 ltac:(rewrite ESP1; lia) (fun x H => I))))|].
    split; [apply (gc_cells_munch m2 m3 A (A + 136) _ _ FR2 MU3); left; ul|].
    split; [exact Hfrsz|]. split; [exact Efd|]. split; [exact Emd|].
    split; [exact Hrel3|].
    split; [apply gz_ok_xnext; [exact Hok| lia]|].
    split; [split; [intros Hs0; exfalso; exact (Hsz Hs0)| intros Hdd; exfalso; exact (Hdd Hd0)]|].
    split; [exact Hmsg|].
    split; [unfold out_ok; intros _; cbn [set_xnext set_x g_x x_next g_strm g_size s_nout s_aout];
            change (s_nout (g_strm ga)) with nout; lia|].
    split; [exact Hain31|].
    split; [exact (user_src_agree m2 m3 sp A (set_xnext (xn + put) ga) Hus2 Hag3)|].
    split; [exact (gc_sub_agree m2 m3 (set_xnext (xn + put) ga) Hsub2 Hag3)|].
    split; [split; [exact ART3| apply (gc_errno_munch1 m2 m3 _ _ Herr2 MU3 WM3); lia]|].
    split; [rewrite FRS1; exact FRS|]. split; [rewrite SP1; exact SP0|].
    split; [rewrite VS1; exact VSH|].
    split; [change (gc_needL (set_xnext (xn + put) ga)) with (gc_needL gh); lia|]. split; [lia|].
    rewrite owned_xnext. exact (live_keep_trans _ _ _ _ _ _ _ LK LK1). }
  cbv beta iota. rewrite Hlen.
  destruct (Z.ltb_spec (xn + put) nout) as [Hmore|Hdone].
  - (* more to write: back to the inner loop's head *)
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _ _ cf1 mat_stable_true HC'p).
    { intros ms <-. eapply (gc_w12l RT AF).
      all: first [exact HA0 | exact HA8 | exact HAh | exact ART2 | rewrite SP1, SP0; exact LOW | exact INA2
                 | (unfold gc_frL in FR2; exact FR2)
                 | exact Hhead2 | exact Hzs2 | exact MI2 | lia | unfold GZ_MAXPUT in *; lia]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ1 _ _ c3 HA3x) as (ms3 & (m3 & a0'' & a1'' & a2'' & -> & GH3 & ZS3 & MU3 & WM3 & MI3) & HA3).
    clear HA3x.
    replace (addr po + xn + put) with (addr po + (xn + put)) in HA3 by lia.
    eapply (IH Σ1 (fun _ => True) (cfg_model cf1) (set_xnext (xn + put) ga) st1 m3 po l0 l1 l2 l3);
      [ exact fdfs_only_true | exact mat_stable_true | exact Hfc2 | exact HA3 | exact (GL3 m3 GH3 MU3 WM3 MI3)
      | exact Hpoa | cbn [set_xnext set_x g_x x_next g_strm]; change (s_nout (g_strm ga)) with nout; lia | ].
    intros Σ4 st4 m4 rr4 w0 w1 w2 f0 f1 f2 f3 f4 f5 f6 f7 z0 z9 z10 z11 w3 w4 w5 w6 F4 fc4 cf4 Hfc4 HA4 HgL4.
    exact (HKw Σ4 st4 m4 rr4 w0 w1 w2 f0 f1 f2 f3 f4 f5 f6 f7 z0 z9 z10 z11 w3 w4 w5 w6 F4 fc4 cf4 Hfc4 HA4 HgL4).
  - (* all written: out is flushed to next_out *)
    assert (Exn : xn + put = nout) by lia.
    destruct n as [|n'].
    { cbn [gz_wloop]. rewrite gunr_munr. apply implMA_unr. }
    cbn [gz_wloop]. cbv zeta.
    replace (x_next (g_x (set_xnext (xn + put) ga)) <? s_nout (g_strm (set_xnext (xn + put) ga))) with false
      by (symmetry; apply Z.ltb_ge; cbn [set_xnext set_x g_x x_next g_strm]; change (s_nout (g_strm ga)) with nout; lia).
    rewrite gret_mret.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _ _ cf1 mat_stable_true HC'p).
    { intros ms <-. eapply (gc_w12d RT AF).
      all: first [exact HA0 | exact HA8 | exact HAh | exact ART2 | rewrite SP1, SP0; exact LOW | exact INA2
                 | (unfold gc_frL in FR2; exact FR2)
                 | exact Hhead2 | exact Hzs2 | exact MI2 | lia | unfold GZ_MAXPUT in *; lia]. }
    intros c3 HA3. destruct (asta_unpin RT Σ1 _ _ _ c3 HA3) as [HA3' _].
    destruct (ASTA_unpack RT Σ1 _ _ c3 HA3') as (ms3 & (m3 & a0'' & a1'' & a2'' & -> & GH3 & ZS3 & MU3 & WM3 & MI3) & HA3u).
    pose proof (GL3 m3 GH3 MU3 WM3 MI3) as GL. rewrite Exn in GL |- *.
    exact (HKw Σ1 st1 m3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F2 fc2 c3 Hfc2 HA3u GL).
Qed.

(** [gc_sub] from the next_in cell's value at both memories. *)
Lemma gc_sub_cell : forall mm m2 gh v, gc_sub mm gh -> bytes_at bsegs mm (A + GZ_OFF_STRM) (le8 v) ->
  bytes_at bsegs m2 (A + GZ_OFF_STRM) (le8 v) -> gc_sub m2 gh.
Proof.
  intros mm m2 gh v H Hb Hb' bs off E1 E2. destruct (H bs off E1 E2) as [Hc Hr]. split; [| exact Hr].
  pose proof (le8_bytes_unique mm _ _ _ Hb Hc) as E. rewrite <- E. exact Hb'.
Qed.

(** gz_dloop's round: the write-out part, then the deflate part ([gc_K2]), as the model reads them. *)
Definition gc_WO (gh : G) (prev : Z) : @M St (G * Z)%type :=
  if (s_aout (g_strm gh) =? 0) || (negb (flush =? Z_NO_FLUSH) && (negb (flush =? Z_FINISH) || (prev =? Z_STREAM_END)))
  then gbind gops (gz_wloop gops gfuel gh) (fun x => match x with (g1, r1) =>
         if r1 =? -1 then gret gops (g1, -1)
         else if s_aout (g_strm g1) =? 0 then gret gops (set_xnext 0 (set_nout 0 (set_aout (g_size g1) g1)), 0)
         else gret gops (g1, 0) end)
  else gret gops (gh, 0).

Definition gc_K2 (n : nat) (x : G * Z) : @M St (G * Z)%type :=
  match x with (g2, r2) =>
    if r2 =? -1 then gret gops (g2, -1)
    else match s_z (g_strm g2) with
         | ZDef d =>
             in_read gops g2 (fun inb =>
             match gd_deflate gops d inb (s_aout (g_strm g2)) flush with (d', used, outb, rc) =>
               if rc =? Z_STREAM_ERROR then
                 gbind gops (gz_error gops (out_put outb (in_advance used (set_z (ZDef d') g2))) Z_STREAM_ERROR
                               (Some msg_deflate_corrupt)) (fun g' => gret gops (g', -1))
               else if s_aout (g_strm g2) - s_aout (g_strm (out_put outb (in_advance used (set_z (ZDef d') g2)))) =? 0
               then gret gops (out_put outb (in_advance used (set_z (ZDef d') g2)), 0)
               else gz_dloop gops gfuel n (out_put outb (in_advance used (set_z (ZDef d') g2))) flush rc
             end)
         | _ => gunr gops
         end
  end.

Lemma gc_dloop_S : forall n gh prev, gz_dloop gops gfuel (S n) gh flush prev = gbind gops (gc_WO gh prev) (gc_K2 n).
Proof. reflexivity. Qed.

Definition gc_QD (r : G * Z) (st1 : St) (cf1 : config) : Prop := implMA (gc_KD r) st1 gc_Q cf1.

(** The loop's credit at a stream [d]. *)
Lemma gc_needL_at : forall (gh : G) d, s_z (g_strm gh) = ZDef d ->
  gc_needL gh = C * s_ain (g_strm gh) + psi d (s_ain (g_strm gh)) flush.
Proof. intros gh d Ez. unfold gc_needL, gc_psi. rewrite Ez. reflexivity. Qed.

Lemma gc_needL_defl : forall (gh : G) d' used outb,
  gc_needL (out_put outb (in_advance used (set_z (ZDef d') gh)))
  = C * (s_ain (g_strm gh) - used) + psi d' (s_ain (g_strm gh) - used) flush.
Proof. intros gh d' used outb. reflexivity. Qed.

(** The compression at [GZC_CS] with room in [out]: deflate(strm, flush) by [deflate_cspecA], then back to the loop's
    head (the induction hypothesis [IHn] for the rest of the fuel) when it wrote something, else the exit. *)
Lemma gcA_df : forall (n : nat) (Σc : rts RT) (PMb : Model -> Prop) (mob : Model) (gh : G) (st : St) (mm : mem)
    (l0 l1 l2 l3 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config),
  fdfs_only PMb -> mat_stable PMb -> frm0 fc ->
  ASTA RT Σc (pin PMb mob) (eq (MS (lregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 t3 t4 t5 t6)
                                   F (wz GZC_CS) fc None mm (seg_rom bsegs))) cf ->
  gcL Σc (gc_frL l0 l1 l2 l3) gh st mm -> 0 < s_aout (g_strm gh) ->
  (forall (Σ1 : rts RT) (PMb1 : Model -> Prop) (mob1 : Model) (gh1 : G) (st1 : St) (m1 : mem) (rc : Z)
          (rr1 u0 u1 u2 e2 e3 e4 e5 e6 e7 y3 u3 u4 u5 u6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (cf1 : config),
     fdfs_only PMb1 -> mat_stable PMb1 -> frm0 fc1 ->
     ASTA RT Σ1 (pin PMb1 mob1) (eq (MS (lregs rr1 u0 u1 u2 (wz rc) (wz (s_aout (g_strm gh1))) e2 e3 e4 e5 e6 e7 y3
                                               u3 u4 u5 u6)
                                        F1 (wz GZC_LH) fc1 None m1 (seg_rom bsegs))) cf1 ->
     gcL Σ1 (gc_frL l0 l1 l2 l3) gh1 st1 m1 -> in_int rc ->
     implMA (gz_dloop gops gfuel n gh1 flush rc) st1 gc_QD cf1) ->
  implMA (gc_K2 n (gh, 0)) st gc_QD cf.
Proof.
  intros n Σc PMb mob gh st mm l0 l1 l2 l3 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 t3 t4 t5 t6 F fc cf Hfd Hms Hfc HA
         HgL Hao IHn.
  pose proof HgL as (bb & b48 & Hgi & Hrz & Hbf & Hba & Hcl0 & Hs8).
  pose proof Hgi as Hgi0.
  destruct Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                   & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _ & _ & S4 & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  pose proof Hres as (Rd & _).
  pose proof Hcl0 as (Hsz & Hmw & Hd0).
  pose proof Hok as (_ & Hnext & _ & _ & Hfdr & Hsz31 & _).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hol' & _).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & _ & _ & Hai & _).
  destruct (Hout Hcl0) as (Hxn & Hao0 & Hnao).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive. specialize (Hlive (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hlive. rewrite Hself in Hlive. exact Hlive. }
  assert (HinS : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some gh)))).
  { unfold fp_of. cbn [GzContracts.owned gz_allocs map fst snd]. left. rewrite Hself. reflexivity. }
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (proj1 Hfields Hsz) as (pi & Hpi & Einp).
  destruct (proj1 (proj2 Hfields) (conj Hsz (or_intror Hd0))) as (po & Hpo & _).
  destruct (gc_out_fields gh po nxt inp outp start skip ni no how eof past rst ao Hfields Hcl0 Hpo)
    as (Eoutp & Enxt & Eno & Eao). subst inp outp nxt no ao.
  assert (Hol : zlen (b_data (g_out gh)) = g_size gh).
  { rewrite (Hol' (conj Hsz (or_intror Hd0))). rewrite Hmw. cbn. lia. }
  assert (Elen : zlen (in_avail gh) = s_ain (g_strm gh)).
  { apply (in_avail_len0 addr dblocks iblocks mm gh _ _ _ Hmem). lia. }
  cbv beta iota delta [gc_K2]. change (0 =? -1) with false. cbv iota.
  destruct (s_z (g_strm gh)) as [|d|i] eqn:Ez; [rewrite gunr_munr; apply implMA_unr| | rewrite gunr_munr; apply implMA_unr].
  rewrite (in_read_long gops _ gh _ (GzStale.gz_mem_long bsegs addr dblocks iblocks mm gh _ _ _ Hmem)). cbv beta.
  pose proof Hz as Hz'. unfold gz_zstate in Hz'. rewrite Ez in Hz'. destruct Hz' as (Hzr & Eti & Eto).
  cbv beta in Hzr. rewrite (gz_live_write gh Emd), Hrz in Hzr. change ((0 =? 0) && bb) with bb in Hzr.
  subst ti to.
  assert (Hc0 : bytes_at bsegs mm (A + GZ_OFF_STRM) (le8 (wz ni))).
  { unfold zs_head in Hzs. pose proof (rw_cells_bytes_at bsegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
    apply bytes_at_app in Hb. exact (proj1 Hb). }
  destruct (ni_norm addr dblocks iblocks mm gh (addr pi) (addr po) (addr po + x_next (g_x gh)) start skip ni
              (addr po + s_nout (g_strm gh)) how eof past rst (s_aout (g_strm gh)) Hfields Hmem Hrng Hsz ltac:(lia))
    as [Hfieldsn Hmemn].
  rewrite (zs_head_mod ni) in Hzs.
  assert (Ec0 : wz ni = wz (ni mod 2 ^ 64)).
  { apply bv_eq. rewrite !unsigned_lit_wrap. rewrite Zmod_mod. reflexivity. }
  rewrite Ec0 in Hc0.
  set (ni' := ni mod 2 ^ 64) in *.
  assert (Hni' : 0 <= ni' < 2 ^ 64) by (subst ni'; apply Z.mod_pos_bound; lia).
  set (w := lsub (b_data (g_out gh)) (s_nout (g_strm gh)) (s_aout (g_strm gh))).
  assert (Ew : zlen w = s_aout (g_strm gh))
    by (unfold w, lsub, zlen in *; rewrite length_firstn, length_skipn; lia).
  pose proof FR as FRw. unfold gc_frL in FRw. rewrite gzw_wz in FRw.
  (* to deflate(strm, flush) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gc_w14 RT AF).
    all: first [exact HA0 | exact HA8 | exact HAh | exact HART | exact INA | exact FRw | exact Hzs | exact MI | lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σc _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & u3 & u4 & u5 & u6 & ->) & HA1). clear HA1x.
  rewrite <- Ew.
  lazymatch goal with
  | |- ImplMA.implMA _ _ _ _ ?G ?s ?Q ?c =>
      let e := constr:(gd_deflate gops d (in_avail gh) (zlen w) flush) in
      let G' := eval pattern e in G in
      lazymatch G' with ?k _ => refine (gc_pure e k s Q c _) end
  end.
  apply (implMA_bindK nstep Hnobs).
  rewrite <- (gret_mret _ (gd_deflate gops d (in_avail gh) (zlen w) flush)).
  set (Kx := zkeep addr gh (addr pi) (addr po) (s_nout (g_strm gh))).
  pose proof (zkeep_disj addr dblocks iblocks gh pi po d (s_nout (g_strm gh)) (s_nout (g_strm gh) + zlen w) Hsz Hpi Hpo
                Ez Hdisj ltac:(lia) ltac:(lia) ltac:(lia)) as KD. cbv zeta in KD. rewrite Hself in KD.
  pose proof (owned_in_live addr dblocks iblocks gh pi po d (s_nout (g_strm gh)) (s_nout (g_strm gh) + zlen w) Hsz Hpi
                Hpo Ez ltac:(lia) ltac:(lia) ltac:(lia)) as OI. rewrite Hself in OI.
  pose proof (win_apart addr dblocks iblocks gh pi po d (s_nout (g_strm gh)) (zlen w) Hsz Hpi Hpo Ez Hdisj
                ltac:(lia) ltac:(lia) ltac:(lia)) as WA. rewrite Hself in WA.
  pose proof (gc_dhome gh d Ez Hdisj ltac:(rewrite Hself; exact HA8)) as DH. rewrite Hself in DH.
  pose proof (defl_in_sep addr dblocks iblocks mm gh pi po d (addr pi) (addr po) (addr po + x_next (g_x gh)) start skip ni'
                (addr po + s_nout (g_strm gh)) how eof past rst (s_aout (g_strm gh)) Hcl0 Hpi Hpo Ez Hfieldsn Hmemn
                Hdisj ltac:(lia) Hout Hol) as Hsep.
  pose proof (DEFLA (owned (Some gh)) (A + GZ_OFF_STRM) ni' (addr po + s_nout (g_strm gh)) flush d bb (in_avail gh) w
                p1 p2 Kx Hfl
                ltac:(destruct (Z.eq_dec flush Z_FINISH) as [E|E]; [right; exact E| left; exact (Hbf E)])
                ltac:(lia) ltac:(lia)
                ltac:(destruct Hsep as [E|[E|E]]; [left; exact E| right; left; exact E| right; right; rewrite Ew; exact E])
                ltac:(unfold dstate_fp; replace (addr po + s_nout (g_strm gh) + zlen w)
                        with (addr po + (s_nout (g_strm gh) + zlen w)) by lia; exact KD)
                ltac:(replace (addr po + s_nout (g_strm gh) + zlen w)
                        with (addr po + (s_nout (g_strm gh) + zlen w)) by lia; exact OI)
                DH WA) as DC.
  unfold call_contract_Ar in DC. rewrite Hcpcd in DC.
  eapply implMA_mono.
  { eapply DC. 15: exact HA1.
    - exact (conj Henv0 (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
    - cbv beta. split.
      { rewrite Elen, Ew. unfold GZ_OFF_STRM. exact Hzs. }
      split; [exact Hzr|].
      split.
      { destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [E0|E0].
        - rewrite (in_avail_nil gh E0). apply bytes_at_nil. lia.
        - exact (avail_bytesA mm gh (addr pi) (addr po) ni' (addr po + x_next (g_x gh)) start skip
                   (addr po + s_nout (g_strm gh)) how eof past rst (s_aout (g_strm gh)) Hfieldsn Hmemn Hsz E0 ltac:(lia)). }
      split.
      { pose proof Hmem as (_ & Hou & _). pose proof (Hou (conj Hsz (or_intror Hd0))) as Ho.
        rewrite <- (firstn_skipn (Z.to_nat (s_nout (g_strm gh))) (b_data (g_out gh))), gzbytes_app in Ho.
        apply u8arr_app in Ho. destruct Ho as [_ Ho2].
        unfold gz_bytes at 1 in Ho2. rewrite length_map, length_firstn in Ho2.
        replace (addr po + Z.of_nat (Nat.min (Z.to_nat (s_nout (g_strm gh))) (length (b_data (g_out gh)))))
          with (addr po + s_nout (g_strm gh)) in Ho2 by (unfold zlen in *; lia).
        unfold w. rewrite (lsub_tail _ _ (s_aout (g_strm gh))) by (unfold zlen in *; lia). exact Ho2. }
      split; [unfold GZ_OFF_STRM; reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split.
      { pose proof (in_place_live addr dblocks iblocks mm gh pi po d (addr pi) (addr po) (addr po + x_next (g_x gh))
                      start skip ni' (addr po + s_nout (g_strm gh)) how eof past rst (s_aout (g_strm gh)) sp
                      (wz (usp + -256)) A Hcl0 Hpi Hpo Ez Hfieldsn Hmemn Hdisj ltac:(lia) Hus Hc0
                      ltac:(rewrite ESP1; lia)) as IP.
        rewrite Hself in IP. eapply in_placeA_of; [exact IP|].
        (* a caller's buffer (in_placeA's third case): gcA_wbs gives its acc and range class *)
        intros Hne Hsp1 _.
        destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [E|E]; [exfalso; exact (Hne (in_avail_nil gh E))|].
        assert (Ha1 : 0 < s_ain (g_strm gh)) by lia.
        pose proof (gcA_wbs _ Σc _ gh st mm _ (addr pi) (addr po) (addr po + x_next (g_x gh)) start skip ni'
                      (addr po + s_nout (g_strm gh)) how eof past rst (s_aout (g_strm gh)) (s_ain (g_strm gh))
                      Hgi0 Hfieldsn Hmemn Hc0 Hsz Ha1 ltac:(lia)) as W.
        apply Forall_inv in W. destruct (W Ha1) as [Wacc Wrng].
        rewrite (in_avail_len addr dblocks iblocks mm gh (addr pi) (addr po) ni' Hmemn E ltac:(lia)).
        pose proof gc_facts as GF. change (bv_unsigned sp) with usp in GF. destruct GF as (_ & GF2 & _ & _ & GF5).
        assert (Hlo : rt_sp0 RT Σc - STACK_WIN <= ni') by (rewrite SP0; rewrite ESP1 in Hsp1; unfold RT_STACK in *; lia).
        pose proof (rng_top16 Σc mm _ _ HART Hlo Ha1 Wrng) as RTOP.
        split; [exact RTOP| exact Wacc]. }
      apply kx_off_owned. apply zkeep_owned; [exact Hsz| exact Hpi| exact Hpo| lia].
    - apply Forall_cons; [| apply Forall_nil]. intros Hin0. rewrite Elen in Hin0 |- *.
      pose proof (gc_ni_rng mm gh (addr pi) (addr po) (addr po + x_next (g_x gh)) start skip ni
                    (addr po + s_nout (g_strm gh)) how eof past rst (s_aout (g_strm gh)) Hfields Hmem Hrng Hsz Hin0)
        as [Hn0 Hn1].
      replace ni' with ni by (subst ni'; rewrite Z.mod_small by lia; reflexivity).
      pose proof (gcA_wbs (fun r => r && bb) Σc _ gh st mm _ (addr pi) (addr po) (addr po + x_next (g_x gh)) start skip
                    ni (addr po + s_nout (g_strm gh)) how eof past rst (s_aout (g_strm gh)) (s_ain (g_strm gh)) Hgi0
                    Hfields Hmem ltac:(rewrite <- Ec0 in Hc0; exact Hc0) Hsz Hin0 ltac:(lia)) as WB.
      apply Forall_inv in WB. exact (WB Hin0).
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP0; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σc VSH). lia.
    - rewrite FRS. lia.
    - rewrite Elen. rewrite (gc_needL_at gh d Ez) in CR. nia.
    - lia. }
  intros [[[d' used] outb] rc] st3 cf3 (Σ3 & HCa & FRS3 & CR3 & SP3 & VS3 & LV3 & LK3). cbv beta iota in CR3, LK3 |- *.
  destruct (ASTA_unpack RT Σ3 _ _ cf3 HCa) as (ms' & (Hpost & Haft) & HC'). clear HCa.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 &
                     -> & Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
  cbv beta iota in HR3, Henv3.
  destruct HR3 as (Ea0 & Hrc & Hused & Hob & Ed & (p13 & p23 & Hzs3) & Hwin3 & b' & Hzr3 & Hli3 & Hfa3 & Hrc3 & Hai3
                   & Hbe3).
  subst e0.
  cbn [ms_mem] in Haft. destruct Haft as (ART3 & MI3 & STK3).
  rewrite ret_pc_even in HC' by (unfold GZC_DF; lia).
  rewrite gzw_wz in HC'.
  pose proof (asta_pin RT Σ3 _ _ cf3 HC') as HC'p.
  rewrite Elen in Hused, Hzs3, Hfa3, Hai3, CR3. rewrite Ew in Hob, Hzs3.
  pose proof Henv3 as (Henv3e & Htp3 & Hlive3 & Hcl3 & Hcf3 & Hbd3).
  assert (INA3 : In (A, 248) (rt_live RT Σ3)).
  { pose proof Hlive3 as Hl3. rewrite Forall_forall in Hl3.
    specialize (Hl3 (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)). cbn [fst snd] in Hl3. rewrite Hself in Hl3. exact Hl3. }
  assert (Hab3 : forall x : word, usp <= bv_unsigned x -> m3 x = mm x).
  { intros x Hx. apply (Labove c st st3 mm m3 (wz (usp + -256)) [] x Hfr3); [rewrite ESP1; lia| exact I]. }
  assert (FR3 : rw_cells bsegs m3 (usp + -256) (gc_frL l0 l1 l2 l3 b48)).
  { apply (rw_cells_agree_nw bsegs mm m3 _ _ FR). intros yq Hyq.
    apply (Labove c st st3 mm m3 (wz (usp + -256)) [] yq Hfr3); [rewrite ESP1; lia| exact I]. }
  assert (Hus_ag : forall bs off, s_src (g_strm gh) = SrcUser bs off -> s_ain (g_strm gh) <> 0 ->
                   forall ua0, ni' = ua0 + off -> 0 < ua0 -> agree_on mm m3 ua0 (zlen bs)).
  { intros bs off Esrc Ha ua0 Eni Hua.
    pose proof (gc_ni_rng mm gh (addr pi) (addr po) (addr po + x_next (g_x gh)) start skip ni
                  (addr po + s_nout (g_strm gh)) how eof past rst (s_aout (g_strm gh)) Hfields Hmem Hrng Hsz
                  ltac:(lia)) as [Hn0 Hn1].
    assert (Eni' : ni' = ni) by (subst ni'; rewrite Z.mod_small by lia; reflexivity).
    apply (user_keep_premise mm m3 sp A gh Hus Hab3 bs off ua0 Esrc Ha Hua); [lia|].
    rewrite <- Eni. exact (rw_cells_prefix bsegs _ _ [C8 (wz ni')] _ Hzs). }
  assert (Hlen3 : zlen (lput (b_data (g_out gh)) (s_nout (g_strm gh)) outb) = zlen (b_data (g_out gh)))
    by (apply lput_len; lia).
  set (g3 := out_put outb (in_advance used (set_z (ZDef d') gh))) in *.
  assert (Hrel3 : gz_rel bsegs addr (fun r => zrd (r && b')) zri d_tin d_tout i_tin i_tout dblocks iblocks m3 A g3).
  { rewrite <- Hself. unfold g3.
    apply (rel_defl addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (fun r => r && b') mm m3 gh d d' used outb pi
             po (addr po + x_next (g_x gh)) (addr pi) (addr po) start skip ni' (addr po + s_nout (g_strm gh)) how eof
             past rst (s_aout (g_strm gh)) pad0 pad1 p13 p23 Hcl0 Hout Hpi Hpo Ez).
    - rewrite Hself. exact Hhead.
    - exact Hfieldsn.
    - exact Hmemn.
    - exact Hdisj.
    - exact Hrng.
    - exact Hol.
    - exact Hkp3.
    - exact Hus_ag.
    - exact Hused.
    - exact Hob.
    - exact Ed.
    - rewrite Hself. exact Hzs3.
    - rewrite (gz_live_write gh Emd), Hrz. rewrite Hself. exact Hzr3.
    - exact Hwin3. }
  assert (Hc3 : bytes_at bsegs m3 (A + GZ_OFF_STRM) (le8 (wz (ni' + used)))).
  { unfold zs_head in Hzs3. pose proof (rw_cells_bytes_at bsegs _ _ _ Hzs3) as Hb. cbn [cells_bytes cbytes] in Hb.
    apply bytes_at_app in Hb. exact (proj1 Hb). }
  assert (GL3 : gcL Σ3 (gc_frL l0 l1 l2 l3) g3 st3 m3).
  { exists b', b48. split.
    2: { split; [exact Hrz|]. split; [intros Hf4; apply Hli3; [exact Hf4| exact (Hbf Hf4)]|].
         split.
         2: { split; [exact Hcl0| exact Hs8]. }
         intros Hb'. unfold g3.
         cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain].
         destruct bb; [pose proof (Hfa3 Hb' (or_introl eq_refl)); lia| pose proof (Hba eq_refl); lia]. }
    split; [unfold g3; apply ck_defl; [exact Hck| lia]|]. split; [exact Hself|].
    split; [split; [unfold g3; rewrite (owned_defl dblocks iblocks gh d d' used outb Ez Ed Hlen3); exact Henv3e|];
            split; [exact Htp3|];
            split; [unfold g3; rewrite (owned_defl dblocks iblocks gh d d' used outb Ez Ed Hlen3); exact Hlive3|];
            split; [exact Hcl3|]; split; [exact Hcf3|];
            unfold g3; rewrite (owned_defl dblocks iblocks gh d d' used outb Ez Ed Hlen3); exact Hbd3|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st3 mm m3 sp (wz (usp + -256)) [] ERRNO_IV Hfr3
                                                  ltac:(rewrite ESP1; lia) (fun x H => I)))|].
    split; [exact FR3|]. split; [exact Hfrsz|]. split; [exact Efd|]. split; [exact Emd|].
    split; [exact Hrel3|].
    split; [unfold g3; apply gz_ok_defl; [exact Hok| exact Hout| exact Hcl0| exact Hol| exact Hused| exact Hob]|].
    split; [split; [intros Hs0; exfalso; exact (Hsz Hs0)| intros Hdd; exfalso; exact (Hdd Hd0)]|].
    split; [exact Hmsg|].
    split; [unfold g3; apply out_ok_defl; [exact Hout| exact Hcl0| exact Hob]|].
    split; [unfold g3; cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm
                             s_ain]; lia|].
    split.
    { unfold g3. apply (user_src_advanceA mm m3 sp A gh (addr pi) (addr po) ni' used Hus Hmemn Hc0 Hc3). lia. }
    split.
    { destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [E0|E0].
      - intros bs off _ Hne. exfalso. apply Hne. unfold g3.
        cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain]. lia.
      - pose proof (gc_ni_rng mm gh (addr pi) (addr po) (addr po + x_next (g_x gh)) start skip ni
                      (addr po + s_nout (g_strm gh)) how eof past rst (s_aout (g_strm gh)) Hfields Hmem Hrng Hsz
                      ltac:(lia)) as [Hn0 Hn1].
        assert (Eni' : ni' = ni) by (subst ni'; rewrite Z.mod_small by lia; reflexivity).
        exact (gc_sub_adv mm m3 gh used ni' Hsub ltac:(lia) ltac:(lia) Hc0 Hc3). }
    split; [exact (conj ART3 (gc_errno_frame _ _ _ _ _ _ Hfr3 Herrno))|].
    split; [rewrite FRS3; exact FRS|]. split; [rewrite SP3; exact SP0|].
    split; [rewrite VS3; exact VSH|].
    split; [unfold g3; rewrite gc_needL_defl; rewrite (gc_needL_at gh d Ez) in CR; lia|].
    split; [lia|].
    unfold g3; rewrite (owned_defl dblocks iblocks gh d d' used outb Ez Ed Hlen3).
    exact (live_keep_trans _ _ _ _ _ _ _ LK LK3). }
  assert (Erc : rc <> Z_STREAM_ERROR) by (unfold Z_OK, Z_STREAM_END, Z_BUF_ERROR, Z_STREAM_ERROR in *; lia).
  rewrite (proj2 (Z.eqb_neq _ _) Erc).
  assert (Ea3 : s_aout (g_strm g3) = zlen w - zlen outb).
  { unfold g3. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_aout].
    lia. }
  assert (Hzo : 0 <= zlen outb) by (unfold zlen; lia).
  pose proof FR3 as FR3w. unfold gc_frL in FR3w. rewrite gzw_wz in FR3w.
  pose proof Hzs3 as Hzs3w. unfold GZ_OFF_STRM in Hzs3w.
  destruct (Z.eq_dec (zlen outb) 0) as [Hob0|Hob0].
  - (* nothing more: the exit *)
    replace (zlen w - s_aout (g_strm g3) =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    rewrite gret_mret. rewrite Hob0, Z.sub_0_r in Hzs3w.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _ _ cf3 mat_stable_true HC'p).
    { intros ms <-. eapply (gc_w15e RT AF).
      all: first [exact HA0 | exact HA8 | exact HAh | exact ART3 | exact INA3 | exact FR3w | exact Hzs3w | exact MI3
                 | unfold in_int, Z_OK, Z_STREAM_END, Z_BUF_ERROR in *; lia | lia]. }
    intros c4 HA4x. destruct (ASTA_unpack RT Σ3 _ _ c4 HA4x) as (ms4 & (a1' & ->) & HA4). clear HA4x.
    unfold gc_QD.
    eapply (gcA_exit Σ3 (fun _ => True) (cfg_model cf3) g3 st3 m3 l0 l1 l2 l3);
      [exact fdfs_only_true| exact mat_stable_true| exact Hfc3| exact HA4| exact GL3|].
    (* the last call wrote nothing into room: all input used, or none was there *)
    unfold g3. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain].
    assert (Hw0 : zlen outb < zlen w) by lia.
    destruct Hrc3 as [Er|[Er|Er]]; [pose proof (Hai3 (or_introl Er) Hw0); lia| pose proof (Hai3 (or_intror Er) Hw0); lia|].
    destruct bb; [| pose proof (Hba eq_refl); lia].
    pose proof (Hbe3 Er eq_refl) as Ein0. rewrite Ein0 in Elen. change (zlen (@nil Z)) with 0 in Elen. lia.
  - (* deflate wrote something: round again *)
    replace (zlen w - s_aout (g_strm g3) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _ _ cf3 mat_stable_true HC'p).
    { intros ms <-. eapply (gc_w15l RT AF).
      all: first [exact HA0 | exact HA8 | exact HAh | exact ART3 | exact INA3 | exact FR3w | exact Hzs3w | exact MI3
                 | unfold in_int, Z_OK, Z_STREAM_END, Z_BUF_ERROR in *; lia | lia]. }
    intros c4 HA4x.
    destruct (ASTA_unpack RT Σ3 _ _ c4 HA4x) as (ms4 & -> & HA4). clear HA4x.
    replace (s_aout (g_strm gh) - zlen outb) with (s_aout (g_strm g3)) in HA4 by lia.
    exact (IHn Σ3 (fun _ => True) (cfg_model cf3) g3 st3 m3 rc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F3 fc3 c4
               fdfs_only_true mat_stable_true Hfc3 HA4 GL3 Hrc).
Qed.

(** The buffer test at [GZC_BT] after the write-out: [out] from its start again when it was full (avail_out = size,
    next_out = x.next = out); then the compression ([gcA_df]). *)
Lemma gcA_bt : forall (n : nat) (Σc : rts RT) (PMb : Model -> Prop) (mob : Model) (gh : G) (st : St) (mm : mem)
    (l0 l1 l2 l3 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x9 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config),
  fdfs_only PMb -> mat_stable PMb -> frm0 fc ->
  ASTA RT Σc (pin PMb mob) (eq (MS (bregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x9 x10 x11 t3 t4 t5 t6)
                                   F (wz GZC_BT) fc None mm (seg_rom bsegs))) cf ->
  gcL Σc (gc_frL l0 l1 l2 l3) gh st mm ->
  (forall (Σ1 : rts RT) (PMb1 : Model -> Prop) (mob1 : Model) (gh1 : G) (st1 : St) (m1 : mem) (rc : Z)
          (rr1 u0 u1 u2 e2 e3 e4 e5 e6 e7 y3 u3 u4 u5 u6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (cf1 : config),
     fdfs_only PMb1 -> mat_stable PMb1 -> frm0 fc1 ->
     ASTA RT Σ1 (pin PMb1 mob1) (eq (MS (lregs rr1 u0 u1 u2 (wz rc) (wz (s_aout (g_strm gh1))) e2 e3 e4 e5 e6 e7 y3
                                               u3 u4 u5 u6)
                                        F1 (wz GZC_LH) fc1 None m1 (seg_rom bsegs))) cf1 ->
     gcL Σ1 (gc_frL l0 l1 l2 l3) gh1 st1 m1 -> in_int rc ->
     implMA (gz_dloop gops gfuel n gh1 flush rc) st1 gc_QD cf1) ->
  implMA (if s_aout (g_strm gh) =? 0 then gret gops (set_xnext 0 (set_nout 0 (set_aout (g_size gh) gh)), 0)
          else gret gops (gh, 0)) st (fun a s' c' => implMA (gc_K2 n a) s' gc_QD c') cf.
Proof.
  intros n Σc PMb mob gh st mm l0 l1 l2 l3 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x9 x10 x11 t3 t4 t5 t6 F fc cf Hfd Hms
         Hfc HA HgL IHn.
  pose proof HgL as (bb & b48 & Hgi & Hrz & Hbf & Hba & Hcl0 & Hs8).
  pose proof Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                     & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  pose proof Hcl0 as (Hsz & Hmw & Hd0).
  pose proof Hok as (_ & _ & _ & _ & _ & Hsz31 & _).
  destruct (Hout Hcl0) as (Hxn & Hao0 & Hnao).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { pose proof Hlive as Hl. rewrite Forall_forall in Hl. specialize (Hl (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hl. rewrite Hself in Hl. exact Hl. }
  assert (HinS : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some gh)))).
  { unfold fp_of. cbn [GzContracts.owned gz_allocs map fst snd]. left. rewrite Hself. reflexivity. }
  pose proof FR as FRw. unfold gc_frL in FRw. rewrite gzw_wz in FRw.
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (proj1 (proj2 Hfields) (conj Hsz (or_intror Hd0))) as (po & Hpo & _).
  destruct (gc_out_fields gh po nxt inp outp start skip ni no how eof past rst ao Hfields Hcl0 Hpo)
    as (Eoutp & Enxt & Eno & Eao). subst outp nxt no ao.
  assert (Hc0 : bytes_at bsegs mm (A + GZ_OFF_STRM) (le8 (wz ni))).
  { unfold zs_head in Hzs. pose proof (rw_cells_bytes_at bsegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
    apply bytes_at_app in Hb. exact (proj1 Hb). }
  pose proof Hzs as Hzsw. unfold GZ_OFF_STRM in Hzsw.
  destruct (Z.eq_dec (s_aout (g_strm gh)) 0) as [Hz0|Hz0].
  - (* out is full: from its start again *)
    rewrite (proj2 (Z.eqb_eq _ _) Hz0). rewrite gret_mret.
    rewrite Hz0 in Hzsw.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σc PMb mob _ _ cf Hms HA).
    { intros ms <-. eapply (gc_w13r RT AF).
      all: first [exact HA0 | exact HA8 | exact HAh | exact HART | rewrite SP0; exact LOW | exact INA | exact FRw
                 | exact Hhead | exact Hzsw | exact MI | ul | lia]. }
    intros c1 HA1x. cbv beta.
    destruct (ASTA_unpack RT Σc _ _ c1 HA1x) as (ms1 & (m1 & a0' & a1' & -> & GH1 & ZS1 & MU1 & WM1 & MI1) & HA1).
    clear HA1x.
    set (g2 := set_xnext 0 (set_nout 0 (set_aout (g_size gh) gh))).
    assert (Eo : owned (Some g2) = owned (Some gh)) by reflexivity.
    assert (MU1' : munch ((lo, bv_unsigned (wz (usp + -256))) :: fp_of addr (owned (Some gh))) mm m1).
    { eapply munch_weaken; [|exact MU1]. intros xq Hxq. destruct Hxq as [_ Hxq].
      pose proof (outside_in _ _ _ _ Hxq HinS) as Hn. unfold GZ_STATE_SIZE in Hn.
      cbn [outside]. split; [lia| exact I]. }
    destruct (Lown c st mm m1 _ _ tp lo Henv0 MU1' WM1 MI1) as [Henv1 Hfr1].
    assert (ART1 : ART RT Σc m1).
    { apply (ART_of_munch RT AF Σc mm m1 _ lo HART ltac:(rewrite SP0; exact LOW) MU1 WM1).
      apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
      split; [exact INA| lia]. }
    assert (Hc1 : bytes_at bsegs m1 (A + GZ_OFF_STRM) (le8 (wz ni))).
    { unfold zs_head in ZS1. pose proof (rw_cells_bytes_at bsegs _ _ _ ZS1) as Hb. cbn [cells_bytes cbytes] in Hb.
      apply bytes_at_app in Hb. unfold GZ_OFF_STRM. exact (proj1 Hb). }
    assert (Hrel1 : gz_rel bsegs addr (fun r => zrd (r && bb)) zri d_tin d_tout i_tin i_tout dblocks iblocks m1 A g2).
    { rewrite <- Hself. unfold g2.
      apply (rel_hz addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri (fun r => r && bb) A (A + 176) mm
               m1 gh (set_xnext 0 (set_nout 0 (set_aout (g_size gh) gh))) (addr po + x_next (g_x gh)) inp (addr po)
               start skip ni (addr po + s_nout (g_strm gh)) ti to how eof past rst (s_aout (g_strm gh)) (addr po) start
               skip (addr po) how eof past rst (g_size gh) pad0 pad1 p1 p2); try reflexivity.
      - exact Hfields.
      - exact Hmem.
      - rewrite Hself. exact Hz.
      - exact Hdisj.
      - exact Hrng.
      - exact MU1.
      - exact WM1.
      - rewrite Hself. lia.
      - rewrite Hself. lia.
      - rewrite Hself. exact GH1.
      - rewrite Hself. unfold GZ_OFF_STRM. exact ZS1.
      - destruct Hfields as (Hf1 & Hf2' & Hf3 & Hf4' & Hf5 & Hf6 & Hf7 & Hf8).
        split; [exact Hf1|]. split; [exact Hf2'|].
        split; [intros _ _; cbn [set_xnext set_x set_nout set_aout set_strm g_x g_strm x_next]; lia|].
        split; [exact Hf4'|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7|].
        split; [| exact (proj2 Hf8)].
        intros _. cbn [set_xnext set_x set_nout set_aout set_strm g_x g_strm g_size s_nout s_aout]. split; lia. }
    assert (GL2 : gcL Σc (gc_frL l0 l1 l2 l3) g2 st m1).
    { exists bb, b48. split; [| split; [exact Hrz| split; [exact Hbf| split; [exact Hba| split; [exact Hcl0| exact Hs8]]]]].
      split; [apply (ck_same g gh); [exact Hck| reflexivity ..]|]. split; [exact Hself|].
      split; [split; [rewrite Eo; exact Henv1|]; split; [exact Htp|]; split; [rewrite Eo; exact Hlive|];
              split; [exact Hcl|]; split; [exact Hcf|]; rewrite Eo; exact Hbd|].
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st mm m1 sp (wz (usp + -256)) [] ERRNO_IV Hfr1
                                                    ltac:(rewrite ESP1; lia) (fun x H => I)))|].
      split; [apply (gc_cells_munch mm m1 A (A + 176) _ _ FR MU1); left; ul|].
      split; [exact Hfrsz|]. split; [exact Efd|]. split; [exact Emd|].
      split; [exact Hrel1|].
      split; [exact (gz_ok_outreset gh Hok)|].
      split; [split; [intros Hs0; exfalso; exact (Hsz Hs0)| intros Hdd; exfalso; exact (Hdd Hd0)]|].
      split; [exact Hmsg|].
      split; [unfold out_ok, g2; intros _; cbn [set_xnext set_x set_nout set_aout set_strm g_x g_strm g_size x_next
                                                 s_nout s_aout]; lia|].
      split; [exact Hain31|].
      split; [exact (user_src_cell mm m1 sp A g2 (wz ni) Hus Hc0 Hc1)|].
      split; [exact (gc_sub_cell mm m1 g2 (wz ni) Hsub Hc0 Hc1)|].
      split; [split; [exact ART1| pose proof (gc_errno_far Σc mm A 248 HART INA) as Hfar;
                                  apply (gc_errno_munch1 mm m1 _ _ Herrno MU1 WM1); lia]|].
      split; [exact FRS|]. split; [exact SP0|]. split; [exact VSH|].
      split; [change (gc_needL g2) with (gc_needL gh); exact CR|]. split; [exact LV|].
      rewrite Eo. exact LK. }
    exact (gcA_df n Σc PMb mob g2 st m1 l0 l1 l2 l3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc c1 Hfd Hms Hfc HA1 GL2
                  ltac:(unfold g2; cbn [set_xnext set_x set_nout set_aout set_strm g_strm s_aout]; lia) IHn).
  - rewrite (proj2 (Z.eqb_neq _ _) Hz0). rewrite gret_mret.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σc PMb mob _ _ cf Hms HA).
    { intros ms <-. eapply (gc_w13n RT AF).
      all: first [exact HA0 | exact HA8 | exact HAh | exact HART | exact INA | exact FRw | exact Hhead | exact Hzsw
                 | exact MI | lia]. }
    intros c1 HA1x. cbv beta.
    destruct (ASTA_unpack RT Σc _ _ c1 HA1x) as (ms1 & (a0' & ->) & HA1). clear HA1x.
    exact (gcA_df n Σc PMb mob gh st mm l0 l1 l2 l3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc c1 Hfd Hms Hfc HA1 HgL
                  ltac:(lia) IHn).
Qed.

(** gz_wloop with nothing to write is its [ret]. *)
Lemma gc_wloop_nil : forall (k : nat) (gh : G) (st : St) (Q : G * Z -> St -> config -> Prop) (cf : config),
  s_nout (g_strm gh) <= x_next (g_x gh) -> implMA (gret gops (gh, 0)) st Q cf -> implMA (gz_wloop gops k gh) st Q cf.
Proof.
  intros [|k] gh st Q cf Hge H.
  - cbn [gz_wloop]. rewrite gunr_munr. apply implMA_unr.
  - cbn [gz_wloop]. cbv zeta. rewrite (proj2 (Z.ltb_ge _ _) Hge). exact H.
Qed.

(** The write-out at [GZC_WO]: [out] written from x.next to next_out ([gcA_wl]), then the buffer test ([gcA_bt]). *)
Lemma gcA_wo : forall (n : nat) (Σc : rts RT) (PMb : Model -> Prop) (mob : Model) (gh : G) (st : St) (mm : mem)
    (l0 l1 l2 l3 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config),
  fdfs_only PMb -> mat_stable PMb -> frm0 fc ->
  ASTA RT Σc (pin PMb mob) (eq (MS (lregs rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 t3 t4 t5 t6)
                                   F (wz GZC_WO) fc None mm (seg_rom bsegs))) cf ->
  gcL Σc (gc_frL l0 l1 l2 l3) gh st mm ->
  (forall (Σ1 : rts RT) (PMb1 : Model -> Prop) (mob1 : Model) (gh1 : G) (st1 : St) (m1 : mem) (rc : Z)
          (rr1 u0 u1 u2 e2 e3 e4 e5 e6 e7 y3 u3 u4 u5 u6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (cf1 : config),
     fdfs_only PMb1 -> mat_stable PMb1 -> frm0 fc1 ->
     ASTA RT Σ1 (pin PMb1 mob1) (eq (MS (lregs rr1 u0 u1 u2 (wz rc) (wz (s_aout (g_strm gh1))) e2 e3 e4 e5 e6 e7 y3
                                               u3 u4 u5 u6)
                                        F1 (wz GZC_LH) fc1 None m1 (seg_rom bsegs))) cf1 ->
     gcL Σ1 (gc_frL l0 l1 l2 l3) gh1 st1 m1 -> in_int rc ->
     implMA (gz_dloop gops gfuel n gh1 flush rc) st1 gc_QD cf1) ->
  implMA (gbind gops (gz_wloop gops gfuel gh) (fun x => match x with (g1, r1) =>
            if r1 =? -1 then gret gops (g1, -1)
            else if s_aout (g_strm g1) =? 0 then gret gops (set_xnext 0 (set_nout 0 (set_aout (g_size g1) g1)), 0)
            else gret gops (g1, 0) end))
    st (fun a s' c' => implMA (gc_K2 n a) s' gc_QD c') cf.
Proof.
  intros n Σc PMb mob gh st mm l0 l1 l2 l3 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 t3 t4 t5 t6 F fc cf Hfd Hms Hfc HA
         HgL IHn.
  pose proof HgL as (bb & b48 & Hgi & Hrz & Hbf & Hba & Hcl0 & Hs8).
  pose proof Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                     & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  pose proof Hcl0 as (Hsz & Hmw & Hd0).
  pose proof Hok as (_ & _ & _ & _ & _ & Hsz31 & _).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hol' & _).
  destruct (Hout Hcl0) as (Hxn & Hao0 & Hnao).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { pose proof Hlive as Hl. rewrite Forall_forall in Hl. specialize (Hl (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hl. rewrite Hself in Hl. exact Hl. }
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (proj1 (proj2 Hfields) (conj Hsz (or_intror Hd0))) as (po & Hpo & _).
  destruct (gc_out_fields gh po nxt inp outp start skip ni no how eof past rst ao Hfields Hcl0 Hpo)
    as (Eoutp & Enxt & Eno & Eao). subst outp nxt no ao.
  assert (Hol : zlen (b_data (g_out gh)) = g_size gh).
  { rewrite (Hol' (conj Hsz (or_intror Hd0))). rewrite Hmw. cbn. lia. }
  assert (Hpo_rng : 0 < addr po /\ addr po + g_size gh < 2 ^ 63).
  { assert (Hino : In (po, zlen (b_data (g_out gh))) (owned (Some gh))).
    { cbn [GzContracts.owned gz_allocs]. right. apply in_owned_out; [exact Hsz| exact Hpo]. }
    assert (Hin : In (addr po, addr po + zlen (b_data (g_out gh))) (gz_fp addr dblocks iblocks gh)).
    { change (gz_fp addr dblocks iblocks gh) with (fp_of addr (owned (Some gh))).
      exact (in_fp addr _ (po, zlen (b_data (g_out gh))) Hino). }
    pose proof Hrng as Hr. rewrite Forall_forall in Hr. specialize (Hr _ Hin). cbn [fst snd] in Hr. lia. }
  pose proof Hzs as Hzsw. unfold GZ_OFF_STRM in Hzsw.
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  destruct (Z.ltb_spec (x_next (g_x gh)) (s_nout (g_strm gh))) as [Hlt|Hge].
  - (* 1.4: __errno_location and its granule end in the frame's slot 48, then the inner loop *)
    pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _).
    assert (ESP1 : bv_unsigned (wz (bv_unsigned sp + -256)) = bv_unsigned sp + -256) by (apply unsigned_lit; ul).
    pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
    pose proof FR as FRw. unfold gc_frL in FRw. rewrite gzw_wz in FRw.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ cf Hms HA).
    { intros ms <-. eapply (gc_w10w RT AF).
      all: first [exact HA0 | exact HA8 | exact HAh | exact HART | rewrite SP0; exact LOW | exact INA | exact FRw
                 | exact STK | exact USPH | exact LOS | exact HAlo | exact Hhead | exact Hzsw | exact Htp | exact MI
                 | ul | lia]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σc _ _ c1 HA1x)
      as (ms1 & (m1 & b48' & a0' & a1' & -> & FR1 & STK1 & GH1 & ZS1 & MU1 & WM1 & MI1) & HA1). clear HA1x.
    assert (HgL1 : gcL Σc (gc_frL l0 l1 l2 l3) gh st m1).
    { exists bb, b48'. split; [| split; [exact Hrz| split; [exact Hbf| split; [exact Hba| split; [exact Hcl0| exact Hs8]]]]].
      apply (gcI_frame (fun r => r && bb) Σc _ (gc_frL l0 l1 l2 l3 b48') gh st mm m1 (gc_needL gh) Hgi MU1 WM1 MI1);
        [unfold gc_frL; rewrite gzw_wz; exact FR1| reflexivity]. }
    eapply (gcA_wl gfuel Σc PMb mob gh st m1 po l0 l1 l2 l3);
      [exact Hfd| exact Hms| exact Hfc| exact HA1| exact HgL1| exact Hpo| exact Hlt| ].
    intros Σ1 st1 m2 rr1 u0 u1 u2 e0 e1 e2 e3 e4 e5 e6 e7 y0 y9 y10 y11 u3 u4 u5 u6 F1 fc1 cf1 Hfc1 HA2 HgL2.
    cbv beta iota. change (0 =? -1) with false. cbv iota.
    exact (gcA_bt n Σ1 (fun _ => True) (cfg_model cf1) _ st1 m2 l0 l1 l2 l3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  F1 fc1 cf1 fdfs_only_true mat_stable_true Hfc1 (asta_pin RT Σ1 _ _ cf1 HA2) HgL2 IHn).
  - apply gc_wloop_nil; [exact Hge|]. rewrite gret_mret.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σc PMb mob _ _ cf Hms HA).
    { intros ms <-. eapply (gc_w10d RT AF).
      all: first [exact HA0 | exact HA8 | exact HAh | exact HART | exact INA | exact Hhead | exact Hzsw | exact MI
                 | lia]. }
    intros c1 HA1x. cbv beta iota. change (0 =? -1) with false. cbv iota.
    destruct (ASTA_unpack RT Σc _ _ c1 HA1x) as (ms1 & (x0' & a0' & x10' & ->) & HA1). clear HA1x.
    exact (gcA_bt n Σc PMb mob gh st mm l0 l1 l2 l3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc c1 Hfd Hms Hfc HA1 HgL
                  IHn).
Qed.

(** The compressing loop ([gz_dloop]) from its head at [GZC_LH] (ret in a0, avail_out in a1), by induction on the
    fuel: the head's branches (PGzcompWB's gc_w9a-e) to the write-out ([gcA_wo]) or straight to the compression
    ([gcA_df]). *)
Lemma gcA_dloop : forall (n : nat) (Σc : rts RT) (PMb : Model -> Prop) (mob : Model) (gh : G) (st : St) (mm : mem)
    (prev : Z) (l0 l1 l2 l3 rr t0 t1 t2 a2 a3 a4 a5 a6 a7 x3 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config),
  fdfs_only PMb -> mat_stable PMb -> frm0 fc ->
  ASTA RT Σc (pin PMb mob) (eq (MS (lregs rr t0 t1 t2 (wz prev) (wz (s_aout (g_strm gh))) a2 a3 a4 a5 a6 a7 x3
                                          t3 t4 t5 t6)
                                   F (wz GZC_LH) fc None mm (seg_rom bsegs))) cf ->
  gcL Σc (gc_frL l0 l1 l2 l3) gh st mm -> in_int prev ->
  implMA (gz_dloop gops gfuel n gh flush prev) st gc_QD cf.
Proof.
  induction n as [|n IH]; intros Σc PMb mob gh st mm prev l0 l1 l2 l3 rr t0 t1 t2 a2 a3 a4 a5 a6 a7 x3 t3 t4 t5 t6 F fc
                          cf Hfd Hms Hfc HA HgL Hprev.
  { cbn [gz_dloop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof (fun Σ1 PMb1 mob1 gh1 st1 m1 rc rr1 u0 u1 u2 e2 e3 e4 e5 e6 e7 y3 u3 u4 u5 u6 F1 fc1 cf1 =>
                IH Σ1 PMb1 mob1 gh1 st1 m1 rc l0 l1 l2 l3 rr1 u0 u1 u2 e2 e3 e4 e5 e6 e7 y3 u3 u4 u5 u6 F1 fc1 cf1) as IHn.
  rewrite gc_dloop_S, gbind_mbind. apply (implMA_bindK nstep Hnobs).
  pose proof HgL as (bb & b48 & Hgi & Hrz & Hbf & Hba & Hcl0 & Hs8).
  pose proof Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                     & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hlaws as (Lmi & _).
  pose proof Hcl0 as (Hsz & Hmw & Hd0).
  pose proof Hok as (_ & _ & _ & _ & _ & Hsz31 & _).
  destruct (Hout Hcl0) as (Hxn & Hao0 & Hnao).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof FR as FRw. unfold gc_frL in FRw. rewrite gzw_wz in FRw.
  unfold gc_WO.
  destruct (Z.eq_dec (s_aout (g_strm gh)) 0) as [Ha0|Ha0].
  - (* out is full: the write-out *)
    rewrite (proj2 (Z.eqb_eq _ _) Ha0). cbn [orb]. rewrite Ha0 in HA.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ cf Hms HA).
    { intros ms <-. eapply gc_w9a. exact MI. }
    intros c1 HA1x. destruct (ASTA_unpack RT Σc _ _ c1 HA1x) as (ms1 & -> & HA1). clear HA1x.
    exact (gcA_wo n Σc PMb mob gh st mm l0 l1 l2 l3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc c1 Hfd Hms Hfc HA1 HgL IHn).
  - rewrite (proj2 (Z.eqb_neq _ _) Ha0). cbn [orb].
    destruct (Z.eq_dec flush Z_NO_FLUSH) as [Hf0|Hf0].
    + (* Z_NO_FLUSH: compress into the rest of out *)
      rewrite (proj2 (Z.eqb_eq _ _) Hf0). cbn [negb andb]. rewrite gret_mret.
      eapply (implMA_ret_evt RT AF nstep _ _ _ Σc PMb mob _ _ cf Hms HA).
      { intros ms <-. eapply gc_w9b. all: first [exact Hf0 | exact MI | lia]. }
      intros c1 HA1x. cbv beta. destruct (ASTA_unpack RT Σc _ _ c1 HA1x) as (ms1 & (a1' & ->) & HA1). clear HA1x.
      exact (gcA_df n Σc PMb mob gh st mm l0 l1 l2 l3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc c1 Hfd Hms Hfc HA1 HgL
                    ltac:(lia) IHn).
    + rewrite (proj2 (Z.eqb_neq _ _) Hf0). cbn [negb andb].
      destruct (Z.eq_dec flush Z_FINISH) as [Hf4|Hf4].
      * rewrite (proj2 (Z.eqb_eq _ _) Hf4). cbn [negb orb]. rewrite Hf4 in FRw.
        destruct (Z.eq_dec prev Z_STREAM_END) as [Hp1|Hp1].
        -- (* Z_FINISH after Z_STREAM_END: write out *)
           rewrite (proj2 (Z.eqb_eq _ _) Hp1). rewrite Hp1 in HA.
           eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ cf Hms HA).
           { intros ms <-. eapply gc_w9e. all: first [exact Hf4 | exact MI | lia]. }
           intros c1 HA1x. destruct (ASTA_unpack RT Σc _ _ c1 HA1x) as (ms1 & (a1' & ->) & HA1). clear HA1x.
           exact (gcA_wo n Σc PMb mob gh st mm l0 l1 l2 l3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc c1 Hfd Hms Hfc HA1 HgL
                         IHn).
        -- (* Z_FINISH, not yet Z_STREAM_END: compress *)
           rewrite (proj2 (Z.eqb_neq _ _) Hp1). rewrite gret_mret.
           eapply (implMA_ret_evt RT AF nstep _ _ _ Σc PMb mob _ _ cf Hms HA).
           { intros ms <-. eapply gc_w9d.
             all: first [exact Hf4 | exact MI | unfold in_int, Z_STREAM_END in *; lia | lia]. }
           intros c1 HA1x. cbv beta.
           destruct (ASTA_unpack RT Σc _ _ c1 HA1x) as (ms1 & (a1' & ->) & HA1). clear HA1x.
           exact (gcA_df n Σc PMb mob gh st mm l0 l1 l2 l3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc c1 Hfd Hms Hfc HA1 HgL
                         ltac:(lia) IHn).
      * (* a flush other than Z_FINISH: write out *)
        rewrite (proj2 (Z.eqb_neq _ _) Hf4). cbn [negb orb andb].
        eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ cf Hms HA).
        { intros ms <-. eapply gc_w9c.
          all: first [exact FRw | exact MI | unfold Z_BLOCK, Z_NO_FLUSH, Z_FINISH in *; lia | lia]. }
        intros c1 HA1x. destruct (ASTA_unpack RT Σc _ _ c1 HA1x) as (ms1 & (a1' & ->) & HA1). clear HA1x.
        exact (gcA_wo n Σc PMb mob gh st mm l0 l1 l2 l3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc c1 Hfd Hms Hfc HA1 HgL
                      IHn).
Qed.

(** The compressing path's budget covers the loop's ([cr_comp]'s form: the potential, and [K] unless input is
    pending). *)
Lemma gc_needL_cp : forall gh : G, gz_ok gh -> gc_needL gh <= Phi gh + K * (1 - gz_ind gh).
Proof.
  intros gh Hok. pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & _ & _ & Hai & _).
  pose proof HKPR as (HKR & HKP & HKK).
  unfold gc_needL, gc_psi, gz_PhiN, gz_ind, gz_phi.
  destruct (s_ain (g_strm gh) =? 0); destruct (s_z (g_strm gh)) as [|d|i];
    try (pose proof (Hpsi_hi d (s_ain (g_strm gh)) flush); pose proof (Hphi d)); nia.
Qed.

Lemma gcI_loop : forall (Σc : rts RT) (fr : list cell) (gh : G) (st : St) (mm : mem),
  gcI (fun r => r) Σc fr gh st mm (Phi gh + K * (1 - gz_ind gh)) ->
  gcI (fun r => r && true) Σc fr gh st mm (gc_needL gh).
Proof.
  intros Σc fr gh st mm (Hck & Hself & Henv & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok & Hfresh & Hmsg & Hout & Hain31
                         & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof (gc_needL_cp gh Hok) as Hn.
  assert (CR' : rt_credit RT Σ - CB + gc_needL gh <= rt_credit RT Σc) by lia.
  assert (Hrel' : gz_rel bsegs addr (fun r => zrd (r && true)) zri d_tin d_tout i_tin i_tout dblocks iblocks mm A gh).
  { apply (gc_rel_fl (fun r => r) (fun r => r && true) mm A gh Hrel). intros S d H. rewrite andb_true_r. exact H. }
  exact (conj Hck (conj Hself (conj Henv (conj Hfr (conj FR (conj Hfrsz (conj Efd (conj Emd (conj Hrel' (conj Hok
           (conj Hfresh (conj Hmsg (conj Hout (conj Hain31 (conj Hus (conj Hsub (conj (conj HART Herrno) (conj FRS (conj SP0 (conj VSH
           (conj CR' (conj LV LK)))))))))))))))))))))).
Qed.

(** The loop's set-up at [GZC_LS] (PGzcompWB's gc_w8: the locals stored in the frame, ret = Z_OK) and the loop. *)
(** The registers after gz_comp's prologue and the direct test (PGzcompWB's pregs, B): s0 = the state, s2 = the
    shadow base, s3 = &size, s4 = its shadow, s8 = flush (loaded from the frame at the direct test); [x3] [x4] [x7]
    [x8] [x10] [x11] are s5 s6 s7 s9 s10 s11. *)
Local Notation pregs rr t0 t1 t2 s1v a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x10 x11 t3 t4 t5 t6 :=
  (mkR rr (wz (bv_unsigned sp + -256)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7
       (wz SHB) (wz (A + 40)) (wz ((A + 40) ≫ 3 + SHB)) x3 x4 x7 (wz flush) x8 x10 x11 t3 t4 t5 t6).
(** The same at the direct test, before flush is loaded: s8 free ([x9]). *)
Local Notation pregsD rr t0 t1 t2 s1v a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x9 x8 x10 x11 t3 t4 t5 t6 :=
  (mkR rr (wz (bv_unsigned sp + -256)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7
       (wz SHB) (wz (A + 40)) (wz ((A + 40) ≫ 3 + SHB)) x3 x4 x7 x9 x8 x10 x11 t3 t4 t5 t6).

Lemma gcA_ls : forall (Σc : rts RT) (PMb : Model -> Prop) (mob : Model) (gh : G) (st : St) (mm : mem) (lc lc2 : list byte)
    (rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x7 x8 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  fdfs_only PMb -> mat_stable PMb -> frm0 fc ->
  ASTA RT Σc (pin PMb mob) (eq (MS (pregs rr t0 t1 t2 (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 104))
                                          (wz ((A + 104) ≫ 3 + SHB)) x7 x8 x10 x11 t3 t4 t5 t6)
                                   F (wz GZC_LS) fc None mm (seg_rom bsegs))) cf ->
  gcI (fun r => r && true) Σc (gc_frame lc (wz flush) (wz A) lc2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) gh st mm (gc_needL gh) ->
  g_reset gh = 0 -> comp_live gh -> (g_size g = 0 -> 8 <= g_size gh) ->
  implMA (gz_dloop gops gfuel gfuel gh flush Z_OK) st gc_QD cf.
Proof.
  intros Σc PMb mob gh st mm lc lc2 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x7 x8 x10 x11 t3 t4 t5 t6 F fc cf Hfd Hms Hfc HA
         Hgi0 Hrz Hcl0 Hs8.
  pose proof Hgi0 as Hgi.
  destruct Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                   & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  pose proof Hcl0 as (Hsz & Hmw & Hd0).
  pose proof Hok as (_ & _ & _ & _ & _ & Hsz31 & _).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hai & _).
  destruct (Hout Hcl0) as (Hxn & Hao0 & Hnao).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { pose proof Hlive as Hl. rewrite Forall_forall in Hl. specialize (Hl (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hl. rewrite Hself in Hl. exact Hl. }
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (proj1 (proj2 Hfields) (conj Hsz (or_intror Hd0))) as (po & Hpo & _).
  destruct (gc_out_fields gh po nxt inp outp start skip ni no how eof past rst ao Hfields Hcl0 Hpo)
    as (Eoutp & Enxt & Eno & Eao). subst outp nxt no ao.
  pose proof Hzs as Hzsw. unfold GZ_OFF_STRM in Hzsw.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gc_w8 RT AF).
    all: first [exact HA0 | exact HA8 | exact HAh | exact HART | rewrite SP0; exact LOW | exact INA | exact FR | exact STK
               | exact USPH | exact LOS | exact HAlo | exact Hhead | exact Hzsw | exact MI | ul | lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σc _ _ c1 HA1x)
    as (ms1 & (m1 & b48 & l0 & l1 & l2 & l3 & a2' & a3' & a4' & a5' & a6' & a7' & s2' & -> & Es2 & FR1 & STK1
               & GH1 & ZS1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x. subst s2'.
  (* the frame's stores *)
  assert (Hgi1 : gcI (fun r => r && true) Σc (gc_frL l0 l1 l2 l3 b48) gh st m1 (gc_needL gh)).
  { apply (gcI_frame (fun r => r && true) Σc _ (gc_frL l0 l1 l2 l3 b48) gh st mm m1 (gc_needL gh) Hgi0 MU1 WM1 MI1);
      [unfold gc_frL; first [exact FR1 | rewrite gzw_wz; exact FR1 | rewrite gzw_wz in FR1; exact FR1]| reflexivity]. }
  apply (gcA_dloop gfuel Σc PMb mob gh st m1 Z_OK l0 l1 l2 l3 rr t0 t1 t2 a2' a3' a4' a5' a6' a7' (wz (A + 40)) t3 t4 t5 t6
           F fc c1 Hfd Hms Hfc).
  - exact HA1.
  - exists true, b48.
    split; [exact Hgi1|]. split; [exact Hrz|]. split; [intros _; reflexivity|]. split; [intros E; discriminate E|].
    split; [exact Hcl0| exact Hs8].
  - unfold in_int, Z_OK. lia.
Qed.

(** gz_comp's compressing branch, as the model reads it: a pending reset first, then the loop and its tail. *)
Definition gc_RS (g0 : G) : @M St (G * bool)%type :=
  if negb (g_reset g0 =? 0) then
    if (s_ain (g_strm g0) =? 0) && (flush =? Z_NO_FLUSH) then gret gops (g0, true)
    else match s_z (g_strm g0) with
         | ZDef d => gret gops (set_reset 0 (set_z (ZDef (gd_reset gops d)) g0), false)
         | _ => gunr gops
         end
  else gret gops (g0, false).

Definition gc_KC (x : G * bool) : @M St (G * Z)%type :=
  match x with (g1, stop) => if stop then gret gops (g1, 0) else gbind gops (gz_dloop gops gfuel gfuel g1 flush Z_OK) gc_KD
  end.

(** The compressing branch at [GZC_CP]: no reset pending (gc_w6n, the loop); a reset pending, nothing to write and
    Z_NO_FLUSH (gc_w6z, return 0; zlib 1.4: a flush after a completed member starts a new, empty one); a reset
    pending with input or a flush (gc_w6r, deflateReset by [dreset_cspecA], gc_w7's reset = 0, the loop).  The
    credit at entry is gz_comp's [cr_comp] form. *)
Lemma gcA_cp : forall (Σc : rts RT) (PMb : Model -> Prop) (mob : Model) (gh : G) (st : St) (mm : mem) (lc lc2 : list byte)
    (rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  fdfs_only PMb -> mat_stable PMb -> frm0 fc ->
  ASTA RT Σc (pin PMb mob) (eq (MS (pregs rr t0 t1 t2 (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x10 x11
                                          t3 t4 t5 t6)
                                   F (wz GZC_CP) fc None mm (seg_rom bsegs))) cf ->
  gcI (fun r => r) Σc (gc_frame lc (wz flush) (wz A) lc2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) gh st mm
      (Phi gh + K * (1 - gz_ind gh)) ->
  comp_live gh -> (g_size g = 0 -> 8 <= g_size gh) ->
  implMA (gbind gops (gc_RS gh) gc_KC) st gc_Q cf.
Proof.
  intros Σc PMb mob gh st mm lc lc2 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x10 x11 t3 t4 t5 t6 F fc cf Hfd Hms Hfc
         HA Hgi Hcl0 Hs8.
  pose proof Hgi as Hgi0.
  destruct Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                   & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _ & _ & _ & S5).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  pose proof Hres as (_ & Rr).
  pose proof HKPR as (HKR & HKP & HKK).
  pose proof Hcl0 as (Hsz & Hmw & Hd0).
  pose proof Hok as (_ & _ & _ & _ & _ & Hsz31 & _).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hrs & Hsk & _ & _ & Hai & _).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hol' & _).
  destruct (Hout Hcl0) as (Hxn & Hao0 & Hnao).
  pose proof HgfE as [_ HokE0]. destruct (HokE0 g eq_refl) as (_ & HA0' & HA63').
  pose proof Hck as (Edir & Epos & Esk & Eskp & Esz & Hsr).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { pose proof Hlive as Hl. rewrite Forall_forall in Hl. specialize (Hl (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hl. rewrite Hself in Hl. exact Hl. }
  assert (HinS : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some gh)))).
  { unfold fp_of. cbn [GzContracts.owned gz_allocs map fst snd]. left. rewrite Hself. reflexivity. }
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (Erst : rst = g_reset gh).
  { destruct Hfields as (_ & _ & _ & _ & Hfrs & _).
    exact (proj1 (Hfrs ltac:(rewrite Emd; unfold GZ_WRITE, GZ_READ; discriminate))). }
  destruct (proj1 Hfields Hsz) as (pi & Hpi & Einp).
  destruct (proj1 (proj2 Hfields) (conj Hsz (or_intror Hd0))) as (po & Hpo & _).
  destruct (gc_out_fields gh po nxt inp outp start skip ni no how eof past rst ao Hfields Hcl0 Hpo)
    as (Eoutp & Enxt & Eno & Eao). subst inp outp nxt no ao.
  assert (Hol : zlen (b_data (g_out gh)) = g_size gh).
  { rewrite (Hol' (conj Hsz (or_intror Hd0))). rewrite Hmw. cbn. lia. }
  pose proof Hzs as Hzsw. unfold GZ_OFF_STRM in Hzsw.
  unfold gc_RS.
  destruct (Z.eq_dec (g_reset gh) 0) as [Hr0|Hr0].
  - (* no reset pending: the loop *)
    rewrite (proj2 (Z.eqb_eq _ _) Hr0). cbn [negb]. rewrite gbind_mbind, gret_mret. apply gc_pure_r.
    cbv beta iota delta [gc_KC]. rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ cf Hms HA).
    { intros ms <-. eapply (gc_w6n RT AF).
      all: first [exact HA0 | exact HA8 | exact HAh | exact HART | exact INA | exact Hhead | exact Hzsw | exact MI
                 | rewrite Erst; exact Hr0 | lia]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σc _ _ c1 HA1x) as (ms1 & (a0' & a1' & u0 & u1 & u2 & u3 & u4 & u5 & u6 & ->) & HA1).
    clear HA1x.
    exact (gcA_ls Σc PMb mob gh st mm lc lc2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc c1 Hfd Hms Hfc HA1
                  (gcI_loop Σc _ gh st mm Hgi0) Hr0 Hcl0 Hs8).
  - rewrite (proj2 (Z.eqb_neq _ _) Hr0). cbn [negb].
    (* a reset pending with input or a flush: deflateReset (a new member), reset = 0, the loop *)
    assert (gc_cp_reset : s_ain (g_strm gh) <> 0 \/ flush <> Z_NO_FLUSH ->
              implMA (gbind gops (match s_z (g_strm gh) with
                                  | ZDef d => gret gops (set_reset 0 (set_z (ZDef (gd_reset gops d)) gh), false)
                                  | _ => gunr gops
                                  end) gc_KC) st gc_Q cf).
    { intros Hne.
      destruct (s_z (g_strm gh)) as [|d|i] eqn:Ez;
        [rewrite gbind_mbind, gunr_munr; apply (implMA_bindK nstep Hnobs); apply implMA_unr| |
         rewrite gbind_mbind, gunr_munr; apply (implMA_bindK nstep Hnobs); apply implMA_unr].
      pose proof Hz as Hz'. unfold gz_zstate in Hz'. rewrite Ez in Hz'. destruct Hz' as (Hzr & Eti & Eto).
      subst ti to. cbv beta in Hzr.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ cf Hms HA).
      { intros ms <-. eapply (gc_w6r RT AF).
        all: first [exact HA0 | exact HA8 | exact HAh | exact HART | exact INA | exact Hhead | exact Hzsw | exact MI
                   | rewrite Erst; exact Hr0 | unfold in_int in Hrs; rewrite Erst; lia | exact Hne
                   | unfold Z_BLOCK in Hfl; lia | lia]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σc _ _ c1 HA1x) as (ms1 & (a1' & u0 & u1 & u2 & u3 & u4 & u5 & u6 & ->) & HA1).
      clear HA1x.
      rewrite gbind_mbind.
      lazymatch goal with
      | |- ImplMA.implMA _ _ _ _ ?G ?s ?Q ?c =>
          let e := constr:(gd_reset gops d) in
          let G' := eval pattern e in G in
          lazymatch G' with ?k _ => refine (gc_pure e k s Q c _) end
      end.
      apply (implMA_bindK nstep Hnobs).
      rewrite <- (gret_mret _ (gd_reset gops d)).
      set (Kx := zkeep addr gh (addr pi) (addr po) (zlen (b_data (g_out gh)))).
      pose proof (zkeep_disj addr dblocks iblocks gh pi po d (zlen (b_data (g_out gh))) (zlen (b_data (g_out gh))) Hsz
                    Hpi Hpo Ez Hdisj ltac:(lia) ltac:(lia) ltac:(lia)) as KD. cbv zeta in KD. rewrite Hself in KD.
      pose proof (owned_in_live addr dblocks iblocks gh pi po d (zlen (b_data (g_out gh))) (zlen (b_data (g_out gh))) Hsz
                    Hpi Hpo Ez ltac:(lia) ltac:(lia) ltac:(lia)) as OI. rewrite Hself in OI.
      pose proof (gc_dhome gh d Ez Hdisj ltac:(rewrite Hself; exact HA8)) as DH. rewrite Hself in DH.
      pose proof (DRESA (owned (Some gh)) (A + GZ_OFF_STRM) ni (s_ain (g_strm gh)) (d_tin d)
                    (addr po + s_nout (g_strm gh)) (s_aout (g_strm gh)) (d_tout d) d (gz_live gh) p1 p2 Kx
                    ltac:(unfold dstate_fp; exact (disj_all_drop2 _ _ _ _ KD))
                    ltac:(exact (owned_in_drop2 addr _ _ _ _ OI)) DH) as DC.
      unfold call_contract_Ar in DC. rewrite Hcpcr in DC.
      eapply implMA_mono.
      { eapply DC. 15: exact HA1.
        - exact (conj Henv0 (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
        - cbv beta. split; [exact Hzs|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hzr|].
          split; [unfold GZ_OFF_STRM; reflexivity|].
          apply kx_off_owned. apply zkeep_owned; [exact Hsz| exact Hpi| exact Hpo| lia].
        - constructor.
        - rewrite ESP1. lia.
        - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
        - exact Hfc.
        - exact (pin_fdfs_only PMb mob Hfd).
        - exact (pin_mat_stable PMb mob Hms).
        - exact HART.
        - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP0; exact LOW|]. split; [lia|].
          split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
        - rewrite ESP1, (rt_ceil_vsh RT Σ Σc VSH). lia.
        - rewrite FRS. lia.
        - unfold gz_PhiN, gz_ind, gz_phi in CR. rewrite Ez in CR.
          destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [Ez0|Ez0];
            [rewrite (proj2 (Z.eqb_eq _ _) Ez0) in CR| rewrite (proj2 (Z.eqb_neq _ _) Ez0) in CR];
            pose proof (Hphi d); nia.
        - lia. }
      intros d' st1 cf1 (Σ1 & HCa & FRS1 & CR1 & SP1 & VS1 & LV1 & LK1). cbv beta in CR1, LK1 |- *.
      destruct (ASTA_unpack RT Σ1 _ _ cf1 HCa) as (ms' & (Hpost & Haft) & HC'). clear HCa.
      unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F1 & fc1 & m1 &
                         -> & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
      cbv beta in Henv1.
      destruct HR1 as (Ea0r & Ed & Eti' & Eto' & (p1' & p2' & Hzs1) & Hzr1). subst e0.
      cbn [ms_mem] in Haft. destruct Haft as (ART1 & MI1 & STK1).
      rewrite ret_pc_even in HC' by (unfold GZC_DR; lia).
      pose proof (asta_pin RT Σ1 _ _ cf1 HC') as HC'p.
      pose proof Henv1 as (Henv1e & Htp1 & Hlive1 & Hcl1 & Hcf1 & Hbd1).
      assert (INA1 : In (A, 248) (rt_live RT Σ1)).
      { pose proof Hlive1 as Hl1. rewrite Forall_forall in Hl1.
        specialize (Hl1 (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)). cbn [fst snd] in Hl1. rewrite Hself in Hl1. exact Hl1. }
      pose proof (gc_errno_frame _ _ _ _ _ _ Hfr1 Herrno) as Herr1.
      pose proof (gc_errno_far Σ1 m1 A 248 ART1 INA1) as Hfar1.
      assert (Hab1 : forall x : word, usp <= bv_unsigned x -> m1 x = mm x).
      { intros x Hx. apply (Labove c st st1 mm m1 (wz (usp + -256)) [] x Hfr1); [rewrite ESP1; lia| exact I]. }
      assert (FR1 : rw_cells bsegs m1 (usp + -256) (gc_frame lc (wz flush) (wz A) lc2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
      { apply (rw_cells_agree_nw bsegs mm m1 _ _ FR). intros yq Hyq.
        apply (Labove c st st1 mm m1 (wz (usp + -256)) [] yq Hfr1); [rewrite ESP1; lia| exact I]. }
      assert (Hus_ag : forall bs off, s_src (g_strm gh) = SrcUser bs off -> s_ain (g_strm gh) <> 0 ->
                       forall ua0, ni = ua0 + off -> 0 < ua0 -> agree_on mm m1 ua0 (zlen bs)).
      { intros bs off Esrc Ha' ua0 Eni Hua.
        pose proof (gc_ni_rng mm gh (addr pi) (addr po) (addr po + x_next (g_x gh)) start skip ni
                      (addr po + s_nout (g_strm gh)) how eof past rst (s_aout (g_strm gh)) Hfields Hmem Hrng Hsz
                      ltac:(lia)) as [Hn0 Hn1].
        apply (user_keep_premise mm m1 sp A gh Hus Hab1 bs off ua0 Esrc Ha' Hua); [lia|].
        rewrite <- Eni. exact (rw_cells_prefix bsegs _ _ [C8 (wz ni)] _ Hzs). }
      assert (Hrel1 : gz_rel bsegs addr (fun _ : bool => zrd true) zri d_tin d_tout i_tin i_tout dblocks iblocks m1 A
                        (set_z (ZDef d') gh)).
      { rewrite <- Hself.
        apply (rel_setz addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (fun _ => true) mm m1 gh d d' pi po
                 (addr po + x_next (g_x gh)) (addr pi) (addr po) start skip ni (addr po + s_nout (g_strm gh)) how eof
                 past rst (s_aout (g_strm gh)) pad0 pad1 p1' p2' Hcl0 Hpi Hpo Ez).
        - rewrite Hself. exact Hhead.
        - exact Hfields.
        - exact Hmem.
        - exact Hdisj.
        - exact Hrng.
        - exact Hkp1.
        - exact Hus_ag.
        - exact Ed.
        - rewrite Eti', Eto', Hself. exact Hzs1.
        - rewrite Hself. exact Hzr1. }
      pose proof Hrel1 as Hrel1'.
      destruct Hrel1' as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 &
                          ao1 & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1w & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _ _ cf1 mat_stable_true HC'p).
      { intros ms <-. eapply (gc_w7 RT AF).
        all: first [exact HA0 | exact HA8 | exact HAh | exact ART1 | rewrite SP1, SP0; exact LOW | exact INA1
                   | exact Hhead1 | exact MI1 | lia]. }
      intros c2 HA2x.
      destruct (ASTA_unpack RT Σ1 _ _ c2 HA2x) as (ms2 & (m2 & a0' & -> & GH2 & MU2 & WM2 & MI2) & HA2). clear HA2x.
      cbv beta. rewrite gret_mret. apply gc_pure_r. cbv beta iota delta [gc_KC]. rewrite gbind_mbind.
      apply (implMA_bindK nstep Hnobs).
      set (g' := set_reset 0 (set_z (ZDef d') gh)).
      assert (Eo : owned (Some g') = owned (Some gh)).
      { unfold g'. rewrite owned_reset. exact (owned_setz dblocks iblocks gh d d' Ez Ed). }
      assert (MU2' : munch ((lo, bv_unsigned (wz (usp + -256))) :: fp_of addr (owned (Some gh))) m1 m2).
      { eapply munch_weaken; [|exact MU2]. intros xq Hxq. destruct Hxq as [_ Hxq].
        pose proof (outside_in _ _ _ _ Hxq HinS) as Hn. unfold GZ_STATE_SIZE in Hn.
        cbn [outside]. split; [lia| exact I]. }
      assert (Henv1o : env c st1 m1 (owned (Some gh)) (wz (usp + -256)) tp lo).
      { exact Henv1e. }
      destruct (Lown c st1 m1 m2 _ _ tp lo Henv1o MU2' WM2 MI2) as [Henv2 Hfr2].
      assert (ART2 : ART RT Σ1 m2).
      { apply (ART_of_munch RT AF Σ1 m1 m2 _ lo ART1 ltac:(rewrite SP1, SP0; exact LOW) MU2 WM2).
        apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
        split; [exact INA1| lia]. }
      assert (Herr2 : errno_cellA m2) by (apply (gc_errno_munch1 m1 m2 _ _ Herr1 MU2 WM2); lia).
      assert (Hzs2 : rw_cells bsegs m2 (A + GZ_OFF_STRM) (zs_head ni1 (s_ain (g_strm (set_z (ZDef d') gh))) ti1 no1 ao1
                                                                  to1 p11 p21)).
      { apply (gc_cells_munch m1 m2 A (A + 136) _ _ Hzs1w MU2). left. unfold GZ_OFF_STRM. lia. }
      assert (Hrel2 : gz_rel bsegs addr (fun r => zrd (r && true)) zri d_tin d_tout i_tin i_tout dblocks iblocks m2 A g').
      { change (addr (g_self g)) with A. rewrite <- Hself. unfold g'.
        apply (rel_hz addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri (fun r => r && true) A (A + 136)
                 m1 m2 (set_z (ZDef d') gh) (set_reset 0 (set_z (ZDef d') gh)) nxt1 inp1 outp1 start1 skip1 ni1 no1 ti1
                 to1 how1 eof1 past1 rst1 ao1 nxt1 start1 skip1 no1 how1 eof1 past1 0 ao1 pad01 pad11 p11 p21);
          try reflexivity.
        - exact Hfields1.
        - exact Hmem1.
        - unfold gz_zstate in Hz1 |- *. rewrite (gz_live_write (set_reset 0 (set_z (ZDef d') gh)) Emd).
          cbn [set_reset set_z set_strm g_strm s_z g_reset g_self] in Hz1 |- *. rewrite Hself. exact Hz1.
        - exact Hdisj1.
        - exact Hrng1.
        - exact MU2.
        - exact WM2.
        - cbn [set_z set_strm g_self]. rewrite Hself. lia.
        - cbn [set_z set_strm g_self]. rewrite Hself. lia.
        - cbn [set_z set_strm g_self]. rewrite Hself. exact GH2.
        - cbn [set_z set_strm g_self]. rewrite Hself. exact Hzs2.
        - destruct Hfields1 as (Hf1 & Hf2' & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
          split; [exact Hf1|]. split; [exact Hf2'|]. split; [exact Hf3|]. split; [exact Hf4|].
          split; [intros Hm; split; [reflexivity| exact (proj2 (Hf5 Hm))]|]. split; [exact Hf6|].
          split; [exact Hf7| exact Hf8]. }
      assert (Hc0 : bytes_at bsegs mm (A + GZ_OFF_STRM) (le8 (wz ni))).
      { unfold zs_head in Hzs. pose proof (rw_cells_bytes_at bsegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
        apply bytes_at_app in Hb. exact (proj1 Hb). }
      assert (Hc2 : bytes_at bsegs m2 (A + GZ_OFF_STRM) (le8 (wz ni))).
      { assert (Hz1c : rw_cells bsegs m2 (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm gh)) 0
                                                                     (addr po + s_nout (g_strm gh)) (s_aout (g_strm gh))
                                                                     0 p1' p2')).
        { apply (gc_cells_munch m1 m2 A (A + 136) _ _ Hzs1 MU2). left. unfold GZ_OFF_STRM. lia. }
        unfold zs_head in Hz1c. pose proof (rw_cells_bytes_at bsegs _ _ _ Hz1c) as Hb. cbn [cells_bytes cbytes] in Hb.
        apply bytes_at_app in Hb. exact (proj1 Hb). }
      apply (gcA_ls Σ1 (fun _ => True) (cfg_model cf1) g' st1 m2 lc lc2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1 fc1 c2
               fdfs_only_true mat_stable_true Hfc1 HA2).
      * split; [unfold g'; apply (ck_same g gh); [exact Hck| reflexivity ..]|]. split; [exact Hself|].
        split; [split; [rewrite Eo; exact Henv2|]; split; [exact Htp1|]; split; [rewrite Eo; exact Hlive1|];
                split; [exact Hcl1|]; split; [exact Hcf1|]; rewrite Eo; exact Hbd1|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Ltrans _ _ _ _ _ _ _ _ _
                         (Lmono c st st1 mm m1 sp (wz (usp + -256)) [] ERRNO_IV Hfr1 ltac:(rewrite ESP1; lia) (fun x H => I))
                         (Lmono c st1 st1 m1 m2 sp (wz (usp + -256)) [] ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia)
                                (fun x H => I))))|].
        split; [apply (gc_cells_munch m1 m2 A (A + 136) _ _ FR1 MU2); left; ul|].
        split; [exact Hfrsz|]. split; [exact Efd|]. split; [exact Emd|].
        split; [exact Hrel2|]. split; [unfold g'; apply gz_ok_reset; [exact Hok| unfold in_int; lia]|].
        split; [split; [intros Hs0; exfalso; exact (Hsz Hs0)| intros Hdd; exfalso; exact (Hdd Hd0)]|].
        split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hain31|].
        split; [exact (user_src_cell mm m2 sp A g' (wz ni) Hus Hc0 Hc2)|].
        split; [exact (gc_sub_cell mm m2 g' (wz ni) Hsub Hc0 Hc2)|].
        split; [exact (conj ART2 Herr2)|]. split; [rewrite FRS1; exact FRS|]. split; [rewrite SP1; exact SP0|].
        split; [rewrite VS1; exact VSH|].
        split.
        { unfold g'. unfold gc_needL, gc_psi. cbn [set_reset set_z set_strm g_strm s_z s_ain].
          unfold gz_PhiN, gz_ind, gz_phi in CR. rewrite Ez in CR.
          pose proof (Hpsi_hi d' (s_ain (g_strm gh)) flush) as Hph.
          destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [Ez0|Ez0];
            [rewrite (proj2 (Z.eqb_eq _ _) Ez0) in CR| rewrite (proj2 (Z.eqb_neq _ _) Ez0) in CR];
            nia. }
        split; [lia|].
        rewrite Eo. exact (live_keep_trans _ _ _ _ _ _ _ LK LK1).
      * reflexivity.
      * exact Hcl0.
      * exact Hs8. }
    destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [Ha0|Ha0];
      [destruct (Z.eq_dec flush Z_NO_FLUSH) as [Hf0|Hf0]|].
    + (* a reset pending, nothing to write, Z_NO_FLUSH: 0, the reset still pending *)
      rewrite (proj2 (Z.eqb_eq _ _) Ha0), (proj2 (Z.eqb_eq _ _) Hf0). cbn [andb].
      rewrite gbind_mbind, gret_mret. apply gc_pure_r.
      cbv beta iota delta [gc_KC]. rewrite gret_mret.
      rewrite Ha0 in Hzsw. rewrite Hf0 in HA.
      eapply (implMA_ret_evt RT AF nstep _ _ _ Σc PMb mob _ _ cf Hms HA).
      { intros ms <-. eapply (gc_w6z RT AF).
        all: first [exact HA0 | exact HA8 | exact HAh | exact HART | rewrite SP0; exact LOW | exact INA | exact FR
                   | exact STK | exact Hhead | exact Hzsw | exact MI | rewrite Erst; exact Hr0
                   | unfold in_int in Hrs; rewrite Erst; lia | ul | lia]. }
      intros c2 HA2. exists Σc.
      destruct (asta_unpin RT Σc PMb mob _ c2 HA2) as [HA2' _].
      assert (HPn : 0 <= K * (1 - gz_ind gh)) by (unfold gz_ind; destruct (s_ain (g_strm gh) =? 0); nia).
      split; [| split; [exact FRS| split; [cbn [fst]; lia
                                          | split; [exact SP0| split; [exact VSH| split; [exact LV| cbn [fst]; exact LK]]]]]].
      apply (asta_mono RT Σc (fun _ => True) _ _ c2 (asta_true RT Σc PMb _ c2 HA2')).
      intros ms (a1' & a2' & t0' & t1' & t2' & t3' & t4' & t5' & t6' & -> & STK2).
      rewrite <- ESP.
      apply (gcA_post Σc gh 0 st mm t0' t1' t2' a1' a2' a3 a4 a5 a6 a7 t3' t4' t5' t6' F fc);
        [ reflexivity | exact Hfc | exact Henv0 | exact Htp | exact Hlive | exact Hcl | exact Hcf | exact Hbd | exact Hfr
        | exact (conj HART Herrno) | exact MI | exact STK2 | | exact Hfresh | exact Hmsg | exact Hout | | | lia | exact Esz
        | exact Epos | exact Edir | intros _; reflexivity | exact Ha0 | intros Hg0; right; exact (Hs8 Hg0) ].
      * split; [split; [rewrite Hself; reflexivity| exact Hrel]|].
        intros g0 E. injection E as <-. split; [exact Hok| exact (conj HA0' HA63')].
      * unfold w_back. split; [rewrite Emd, Hmode; reflexivity|]. split; [exact Efd| exact Hsr].
      * unfold gz_used. rewrite Epos, Esk, Eskp. reflexivity.
    + (* a reset pending, no input, a flush: deflateReset *)
      rewrite (proj2 (Z.eqb_eq _ _) Ha0), (proj2 (Z.eqb_neq _ _) Hf0). cbn [andb].
      apply gc_cp_reset. right. exact Hf0.
    + (* a reset pending with input: deflateReset *)
      rewrite (proj2 (Z.eqb_neq _ _) Ha0). cbn [andb].
      apply gc_cp_reset. left. exact Ha0.
Qed.

(** gcI with less still to cover. *)
Lemma gcI_need : forall (fl : bool -> bool) (Σc : rts RT) (fr : list cell) (gh : G) (st : St) (mm : mem) (n1 n2 : Z),
  n2 <= n1 -> gcI fl Σc fr gh st mm n1 -> gcI fl Σc fr gh st mm n2.
Proof.
  intros fl Σc fr gh st mm n1 n2 Hn (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16
                                      & H17 & H18 & H19 & H20 & CR & LV & LK).
  assert (CR' : rt_credit RT Σ - CB + n2 <= rt_credit RT Σc) by lia.
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj CR' (conj LV LK)))))))))))))))))))))).
Qed.

(** gz_direct_loop with nothing pending is its [ret]. *)
Lemma gc_dl_nil : forall (k : nat) (gh : G) (st : St) (Q : G * Z -> St -> config -> Prop) (cf : config),
  s_ain (g_strm gh) = 0 -> implMA (gret gops (gh, 0)) st Q cf -> implMA (gz_direct_loop gops k gh) st Q cf.
Proof.
  intros [|k] gh st Q cf Ha H.
  - cbn [gz_direct_loop]. rewrite gunr_munr. apply implMA_unr.
  - cbn [gz_direct_loop]. rewrite Ha. exact H.
Qed.

(** The direct test at [GZC_DT] (the buffers allocated): a direct write's loop ([gcA_dl]) or 0 when nothing is
    pending; else the compressing branch ([gcA_cp]). *)
Lemma gcA_dt : forall (Σc : rts RT) (PMb : Model -> Prop) (mob : Model) (gh : G) (st : St) (mm : mem) (lc lc2 : list byte)
    (rr t0 t1 t2 s1x a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x9 x8 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  fdfs_only PMb -> mat_stable PMb -> frm0 fc ->
  ASTA RT Σc (pin PMb mob) (eq (MS (pregsD rr t0 t1 t2 s1x a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x9 x8 x10 x11 t3 t4 t5 t6)
                                   F (wz GZC_DT) fc None mm (seg_rom bsegs))) cf ->
  gcI (fun r => r) Σc (gc_frame lc (wz flush) (wz A) lc2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) gh st mm
      (Phi gh + K * (1 - gz_ind gh)) ->
  g_size gh <> 0 -> (g_size g = 0 -> 8 <= g_size gh) ->
  implMA (if negb (g_direct gh =? 0) then gz_direct_loop gops gfuel gh else gbind gops (gc_RS gh) gc_KC) st gc_Q cf.
Proof.
  intros Σc PMb mob gh st mm lc lc2 rr t0 t1 t2 s1x a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x9 x8 x10 x11 t3 t4 t5 t6 F fc cf Hfd
         Hms Hfc HA Hgi Hsz Hs8.
  pose proof Hgi as Hgi0.
  destruct Hgi as (Hck & Hself & (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr & FR & Hfrsz & Efd & Emd & Hrel & Hok
                   & Hfresh & Hmsg & Hout & Hain31 & Hus & Hsub & (HART & Herrno) & FRS & SP0 & VSH & CR & LV & LK).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  pose proof Hok as (_ & _ & _ & _ & _ & Hsz31 & _ & Hdr & _).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hrs & Hsk & _ & _ & Hai & _).
  pose proof HgfE as [_ HokE0]. destruct (HokE0 g eq_refl) as (_ & HA0' & HA63').
  pose proof Hck as (Edir & Epos & Esk & Eskp & Esz & Hsr).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { pose proof Hlive as Hl. rewrite Forall_forall in Hl. specialize (Hl (g_self gh, GZ_STATE_SIZE) ltac:(left; reflexivity)).
    cbn [fst snd] in Hl. rewrite Hself in Hl. exact Hl. }
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hzs as Hzsw. unfold GZ_OFF_STRM in Hzsw.
  destruct (Z.eq_dec (g_direct gh) 0) as [Hd0|Hdn].
  - (* a compressing write *)
    rewrite (proj2 (Z.eqb_eq _ _) Hd0). cbn [negb].
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ cf Hms HA).
    { intros ms <-. eapply (gc_w3c RT AF).
      all: first [exact HA0 | exact HA8 | exact HAh | exact HART | rewrite SP0; exact LOW | exact INA | exact FR
                 | exact Hhead | exact Hzsw | exact Hd0 | exact MI | lia]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σc _ _ c1 HA1x) as (ms1 & (a0' & a1' & u0 & u1 & u2 & u3 & u4 & u5 & u6 & ->) & HA1).
    clear HA1x.
    eapply (gcA_cp Σc PMb mob gh st mm lc lc2);
      [exact Hfd| exact Hms| exact Hfc| exact HA1| exact Hgi0| exact (conj Hsz (conj Emd Hd0))| exact Hs8].
  - rewrite (proj2 (Z.eqb_neq _ _) Hdn). cbn [negb].
    destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [Ha0|Ha].
    + (* a direct write with nothing pending: 0 *)
      apply gc_dl_nil; [exact Ha0|]. rewrite gret_mret. rewrite Ha0 in Hzsw.
      eapply (implMA_ret_evt RT AF nstep _ _ _ Σc PMb mob _ _ cf Hms HA).
      { intros ms <-. eapply (gc_w3z RT AF).
        all: first [exact HA0 | exact HA8 | exact HAh | exact HART | rewrite SP0; exact LOW | exact INA | exact FR
                   | exact STK | exact Hhead | exact Hzsw | exact Hdn | exact MI | unfold in_int in Hdr; lia | ul | lia]. }
      intros c2 HA2. exists Σc.
      destruct (asta_unpin RT Σc PMb mob _ c2 HA2) as [HA2' _].
      assert (HPn : 0 <= K * (1 - gz_ind gh)) by (unfold gz_ind; destruct (s_ain (g_strm gh) =? 0); nia).
      split; [| split; [exact FRS| split; [cbn [fst]; lia
                                          | split; [exact SP0| split; [exact VSH| split; [exact LV| cbn [fst]; exact LK]]]]]].
      apply (asta_mono RT Σc (fun _ => True) _ _ c2 (asta_true RT Σc PMb _ c2 HA2')).
      intros ms (a1' & a2' & t0' & t1' & t2' & t3' & t4' & t5' & t6' & -> & STK2).
      rewrite <- ESP.
      apply (gcA_post Σc gh 0 st mm t0' t1' t2' a1' a2' a3 a4 a5 a6 a7 t3' t4' t5' t6' F fc);
        [ reflexivity | exact Hfc | exact Henv0 | exact Htp | exact Hlive | exact Hcl | exact Hcf | exact Hbd | exact Hfr
        | exact (conj HART Herrno) | exact MI | exact STK2 | | exact Hfresh | exact Hmsg | exact Hout | | | lia | exact Esz
        | exact Epos | exact Edir | intros _; reflexivity | exact Ha0 | intros Hg0; right; exact (Hs8 Hg0) ].
      * split; [split; [rewrite Hself; reflexivity| exact Hrel]|].
        intros g0 E. injection E as <-. split; [exact Hok| exact (conj HA0' HA63')].
      * unfold w_back. split; [rewrite Emd, Hmode; reflexivity|]. split; [exact Efd| exact Hsr].
      * unfold gz_used. rewrite Epos, Esk, Eskp. reflexivity.
    + (* a direct write: __errno_location, the loop's locals, then the pending input written out *)
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMb mob _ _ cf Hms HA).
      { intros ms <-. eapply (gc_w3d RT AF).
        all: first [exact HA0 | exact HA8 | exact HAh | exact HART | rewrite SP0; exact LOW | exact INA | exact FR
                   | exact STK | exact USPH | exact LOS | exact HAlo | exact Hhead | exact Hzsw | exact Htp | exact Hdn
                   | exact MI | unfold in_int in Hdr; lia | ul | lia]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σc _ _ c1 HA1x)
        as (ms1 & (m1 & l0 & l120 & w128 & w136 & w144 & a0' & a1' & a2' & s8' & s9' & u0 & u1 & u2 & u3 & u4 & u5 & u6
                   & -> & Es8 & FR1 & STK1 & GH1 & ZS1 & MU1 & WM1 & MI1) & HA1).
      clear HA1x. subst s8'.
      assert (HPn : 0 <= K * (1 - gz_ind gh)) by (unfold gz_ind; destruct (s_ain (g_strm gh) =? 0); nia).
      pose proof (gcI_frame (fun r => r) Σc _
                    (gc_frameD l0 (wz flush) (wz A) l120 w128 w136 w144 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) gh st mm m1
                    (Phi gh + K * (1 - gz_ind gh)) Hgi0 MU1 WM1 MI1 FR1 eq_refl) as Hgi1.
      eapply (gcA_dl gfuel Σc PMb mob gh st m1 l0 l120 w128 w136 w144);
        [exact Hfd| exact Hms| exact Hfc| exact HA1
        | exact (gcI_need _ _ _ gh st m1 (Phi gh + K * (1 - gz_ind gh)) (Phi gh) ltac:(lia) Hgi1)
        | exact Hsz| exact Hdn| lia| exact Hs8].
Qed.

(** gz_comp's model after the gz_init part. *)
Definition gc_KI (x : G * Z) : @M St (G * Z)%type :=
  match x with (g0, r0) =>
    if r0 =? -1 then gret gops (g0, -1)
    else if negb (g_direct g0 =? 0) then gz_direct_loop gops gfuel g0 else gbind gops (gc_RS g0) gc_KC
  end.

Lemma gc_comp_eq :
  gz_comp gops gfuel g flush = gbind gops (if g_size g =? 0 then gz_init gops g else gret gops (g, 0)) gc_KI.
Proof. reflexivity. Qed.

(** [gc_sub] at the entry. *)
Lemma gc_sub_entry : gc_sub mE g.
Proof. intros bs off E1 E2. split; [exact (HcellE bs off E1 E2)|]. exists off. split; [exact E1| lia]. Qed.

(** The entry with the buffers allocated (size <> 0): the frame (PGzcompWB's gc_w1n), then the direct test. *)
Lemma gcA_entry_n : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) (gzw flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                              s10 s11 t3 t4 t5 t6 F fc GZC mE)) cf ->
  g_size g <> 0 -> Phi g + K * (1 - gz_ind g) <= CB ->
  implMA (gz_comp gops gfuel g flush) sE gc_Q cf.
Proof.
  intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc HA Hsz HCB.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  pose proof HgfE as [[_ Hrel] HokE0]. destruct (HokE0 g eq_refl) as (Hok & HA0' & HA63').
  pose proof Hok as (_ & _ & _ & _ & _ & Hsz31 & _).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hai & _).
  pose proof (Lstk _ _ _ _ _ _ _ HenvE0) as STK0.
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI0.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  assert (INA : In (A, 248) (rt_live RT Σ)) by (inversion HliveE; assumption).
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hzs as Hzsw. unfold GZ_OFF_STRM in Hzsw.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. rewrite ESP in HAp.
  rewrite gc_comp_eq. rewrite (proj2 (Z.eqb_neq _ _) Hsz). rewrite gbind_mbind, gret_mret. apply gc_pure_r.
  cbv beta iota delta [gc_KI]. change (0 =? -1) with false. cbv iota.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _ _ cf Hms HAp).
  { intros ms <-. eapply (gc_w1n RT AF).
    all: first [exact HA0 | exact HA8 | exact HAh | exact HartE | exact LOW | exact INA | exact STK0 | exact Hhead
               | exact Hzsw | exact (af_client_consts RT AF Σ mE HartE) | exact MI0 | ul | lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x)
    as (ms1 & (m1 & lc & lc2 & u0 & u1 & u2 & a0' & a2' & a3' & a4' & a5' & a6' & a7' & u3 & u4 & u5 & u6 & -> & FR1
               & STK1 & GH1 & ZS1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x. rewrite gzw_wz in HA1. rewrite ?gzw_wz in FR1.
  assert (Henv1 : env c sE m1 (owned (Some g)) (wz (usp + -256)) tp lo).
  { apply (Lpush c sE mE m1 (owned (Some g)) sp (wz (usp + -256)) tp lo HenvE0); [rewrite ESP1; ul| | exact WM1
                                                                                   | exact MI1].
    eapply munch_weaken; [| exact MU1]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. ul. }
  pose proof (Lloc c sE mE m1 sp ERRNO_IV (usp - 256) MU1 WM1 ltac:(do 3 eexists; split; [exact HenvE0| ul])) as Fr1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. ul. }
  assert (Herr1 : errno_cellA m1) by (apply (gc_errno_munch1 mE m1 _ _ HerrE MU1 WM1); right; unfold TP_A; ul).
  assert (Hab : forall x : word, usp <= bv_unsigned x -> m1 x = mE x).
  { intros x Hx. apply MU1. cbn [outside]. split; [lia| exact I]. }
  assert (HK1 : keeps bsegs (gz_fp addr dblocks iblocks g) mE m1).
  { apply (munch_keeps bsegs [(usp - 256, usp)] _ mE m1 MU1 WM1). intros x Hx.
    pose proof (Hheap _ _ _ _ _ _ _ HenvE0) as HB.
    destruct (Z_lt_le_dec x lo) as [Hl|Hl].
    - cbn [outside]. split; [ul| exact I].
    - exfalso. apply Hx. exact (gc_outside_above _ x lo HB Hl). }
  assert (Hrel1 : gz_rel bsegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks m1 A g).
  { apply (gz_rel_keepA (fun r => r) mE m1 g); [exact Hrel| lia| exact HK1|].
    exact (user_keep_premise mE m1 sp A g HusE Hab). }
  assert (Hag1 : agree_on mE m1 (A + GZ_OFF_STRM) 8).
  { apply (gc_agree_munch mE m1 (usp - 256) usp _ _ MU1). right. unfold GZ_OFF_STRM. ul. }
  eapply (gcA_dt Σ PMc (cfg_model cf) g sE m1 lc lc2).
  - exact Hfd.
  - exact Hms.
  - exact Hfc.
  - exact HA1.
  - split; [exact (ck_refl g)|]. split; [reflexivity|].
    split; [exact (conj Henv1 (conj HtpE (conj HliveE (conj HclE (conj HcfE HbdE)))))|].
    split; [exact Fr1|]. split; [exact FR1|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hmode|].
    split; [exact Hrel1|]. split; [exact Hok|]. split; [exact Hfresh0|]. split; [exact Hmsg0|]. split; [exact Hout0|].
    split; [exact Hain0|]. split; [exact (user_src_agree mE m1 sp A g HusE Hag1)|].
    split; [exact (gc_sub_agree mE m1 g gc_sub_entry Hag1)|].
    split; [exact (conj ART1 Herr1)|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [lia|]. split; [lia| apply live_keep_refl].
  - exact Hsz.
  - intros Hg0. exfalso. exact (Hsz Hg0).
Qed.

(** The entry with nothing allocated (size = 0): the frame (PGzcompWB's gc_w1), gz_init by [gz_init_stmtA], then -1
    (gc_w2f) or the direct test (gc_w2s).  The budget: gz_init's charge, a fresh stream's potential, and
    [cr_comp]'s form. *)
Lemma gcA_entry_z : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) (gzw flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                              s10 s11 t3 t4 t5 t6 F fc GZC mE)) cf ->
  g_size g = 0 -> cr_of FGz_init + C * PHI0 + (Phi g + K * (1 - gz_ind g)) <= CB -> (lv_of FGz_init <= li)%nat ->
  implMA (gz_comp gops gfuel g flush) sE gc_Q cf.
Proof.
  intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc HA Hs0 HCB Hli.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof gc_facts as (LOS & LRT & USPH & USP16 & LOW). pose proof Hstk as (S1 & S2 & _).
  pose proof gc_Afacts as (HA0 & HA8 & HAlo & HAh).
  pose proof Hres2 as (Rfk & Rlv).
  pose proof HgfE as [[_ Hrel] HokE0]. destruct (HokE0 g eq_refl) as (Hok & HA0' & HA63').
  pose proof Hok as (_ & _ & _ & _ & _ & Hsz31 & _).
  pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & _ & _ & Hai & _).
  pose proof Hfresh0 as (Hfr0 & Hfr1). destruct (Hfr0 Hs0) as (Ha0 & Hz0).
  pose proof (Lstk _ _ _ _ _ _ _ HenvE0) as STK0.
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI0.
  pose proof (gc_Phi_nn g Hok) as HPg.
  assert (HPn : 0 <= K * (1 - gz_ind g)) by (unfold gz_ind; destruct (s_ain (g_strm g) =? 0); nia).
  assert (HCP : 0 <= C * PHI0) by nia.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -256)) = usp + -256) by (apply unsigned_lit; ul).
  assert (INA : In (A, 248) (rt_live RT Σ)) by (inversion HliveE; assumption).
  pose proof Hrel as Hrel'.
  destruct Hrel' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hzs as Hzsw. unfold GZ_OFF_STRM in Hzsw.
  unfold head_cells in Hhead. rewrite Hs0 in Hhead.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. rewrite ESP in HAp.
  rewrite gc_comp_eq. rewrite (proj2 (Z.eqb_eq _ _) Hs0). rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _ _ cf Hms HAp).
  { intros ms <-. eapply (gc_w1 RT AF).
    all: first [exact HA0 | exact HA8 | exact HAh | exact HartE | exact LOW | exact INA | exact STK0 | exact Hhead
               | exact Hzsw | exact (af_client_consts RT AF Σ mE HartE) | exact MI0 | ul | lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x)
    as (ms1 & (m1 & lc & lc2 & u0 & u1 & u2 & a2' & a3' & a4' & a5' & a6' & a7' & u3 & u4 & u5 & u6 & -> & FR1 & STK1
               & GH1 & ZS1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x. rewrite gzw_wz in HA1. rewrite ?gzw_wz in FR1.
  assert (Henv1 : env c sE m1 (owned (Some g)) (wz (usp + -256)) tp lo).
  { apply (Lpush c sE mE m1 (owned (Some g)) sp (wz (usp + -256)) tp lo HenvE0); [rewrite ESP1; ul| | exact WM1
                                                                                   | exact MI1].
    eapply munch_weaken; [| exact MU1]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. ul. }
  pose proof (Lloc c sE mE m1 sp ERRNO_IV (usp - 256) MU1 WM1 ltac:(do 3 eexists; split; [exact HenvE0| ul])) as Fr1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. ul. }
  assert (Hab : forall x : word, usp <= bv_unsigned x -> m1 x = mE x).
  { intros x Hx. apply MU1. cbn [outside]. split; [lia| exact I]. }
  assert (HK1 : keeps bsegs (gz_fp addr dblocks iblocks g) mE m1).
  { apply (munch_keeps bsegs [(usp - 256, usp)] _ mE m1 MU1 WM1). intros x Hx.
    pose proof (Hheap _ _ _ _ _ _ _ HenvE0) as HB.
    destruct (Z_lt_le_dec x lo) as [Hl|Hl].
    - cbn [outside]. split; [ul| exact I].
    - exfalso. apply Hx. exact (gc_outside_above _ x lo HB Hl). }
  assert (Hrel1 : gz_rel bsegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks m1 A g).
  { apply (gz_rel_keepA (fun r => r) mE m1 g); [exact Hrel| lia| exact HK1|].
    exact (user_keep_premise mE m1 sp A g HusE Hab). }
  assert (Herr1 : errno_cellA m1) by (apply (gc_errno_munch1 mE m1 _ _ HerrE MU1 WM1); right; unfold TP_A; ul).
  (* gz_init(state), with the model's run (for [size_want]) *)
  pose proof (INITA g A Hs0 Hmode Ha0 Hz0 (fun Hd => proj1 (Hfr1 Hd)) Hmsg0) as IC.
  unfold gz_contract_A, call_contract_A in IC. rewrite Hpci in IC.
  eapply implMA_mono.
  { eapply gc_implMA_path. eapply IC. 15: exact HA1.
    - exact (conj Henv1 (conj HtpE (conj HliveE (conj HclE (conj HcfE HbdE))))).
    - cbv beta. split; [| first [reflexivity | rewrite gzw_wz; reflexivity]].
      split; [split; [reflexivity| exact Hrel1]|]. intros g1 E. injection E as <-. exact (conj Hok (conj HA0' HA63')).
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc _ Hfd).
    - exact (pin_mat_stable PMc _ Hms).
    - exact ART1.
    - unfold call_ok. rewrite ESP1. split; [exact STK1|]. split; [exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1. lia.
    - lia.
    - lia.
    - lia. }
  intros [g0 r0] st1 cf1 ((mo0 & tr0 & mo10 & Hpath) & (Σ1 & HCa & FRS1 & CR1 & SP1 & VS1 & LV1 & LK1)).
  cbv beta in LK1 |- *.
  pose proof (gc_init_want g sE mo0 tr0 g0 r0 st1 mo10 Hpath) as Hsw0.
  destruct (ASTA_unpack RT Σ1 _ _ cf1 HCa) as (ms' & (Hpost & Haft) & HC'). clear HCa.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & HR2).
  cbv beta in Henv2. cbn [fst snd] in HR2, Henv2, LK1 |- *.
  destruct HR2 as (([Ea0 Hgf0] & Hfresh2 & Hmsg2 & Hout2) & Hrc & Efd0 & Emd0 & Eai0 & Epos0 & Esk0 & Eskp0 & Esrc0
                   & Edir0 & Hphi0).
  cbn [fst snd] in Ea0, Hgf0, Hfresh2, Hmsg2, Hout2.
  subst e0.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GZC_GI; lia).
  rewrite gzw_wz in HC'.
  pose proof (asta_pin RT Σ1 _ _ cf1 HC') as HC'p.
  pose proof Hgf0 as [[Hfile0 Hrel0] Hok0']. destruct (Hok0' g0 eq_refl) as (Hok0 & _ & _).
  pose proof Henv2 as (Henv2e & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  pose proof (gc_errno_frame _ _ _ _ _ _ Hfr2 Herr1) as Herr2.
  assert (FR2 : rw_cells bsegs m2 (usp + -256) (gc_frame lc (wz flush) (wz A) lc2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FR1). intros yq Hyq.
    apply (Labove c sE st1 m1 m2 (wz (usp + -256)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  pose proof (Lmono c sE st1 m1 m2 sp (wz (usp + -256)) [] ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun x H => I)) as Fr2.
  assert (Ea00 : s_ain (g_strm g0) = 0) by (rewrite Eai0; exact Ha0).
  assert (Hphig : gz_phi phi g = 0) by (unfold gz_phi; rewrite Hz0; reflexivity).
  assert (Hcr0 : Phi g0 + K * (1 - gz_ind g0) <= CB - cr_of FGz_init).
  { unfold gz_PhiN, gz_ind in *. rewrite Ea00. rewrite Ha0 in HCB.
    rewrite Hphig in HCB. change (0 =? 0) with true in *. cbv iota in *.
    nia. }
  assert (HPn0 : 0 <= K * (1 - gz_ind g0)) by (unfold gz_ind; rewrite Ea00; cbn; nia).
  cbv beta iota delta [gc_KI].
  destruct Hrc as [[Er0 Hsz8] | [Er0 Esz0]]; subst r0.
  - (* gz_init gave the buffers: the direct test *)
    change (0 =? -1) with false. cbv iota.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _ _ cf1 mat_stable_true HC'p).
    { intros ms <-. eapply gc_w2s. exact MI2. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σ1 _ _ c2 HA2x) as (ms2 & -> & HA2). clear HA2x.
    eapply (gcA_dt Σ1 (fun _ => True) (cfg_model cf1) g0 st1 m2 lc lc2).
    + exact fdfs_only_true.
    + exact mat_stable_true.
    + exact Hfc2.
    + exact HA2.
    + split; [exact (ck_ain0 g g0 Hs0 Epos0 Esk0 Eskp0 Edir0 Esrc0 (Hsw0 eq_refl) Ea00)|].
      split; [symmetry; exact Hfile0|].
      split; [exact Henv2|]. split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Fr1 Fr2)|]. split; [exact FR2|].
      split; [reflexivity|]. split; [exact Efd0|]. split; [rewrite Emd0; exact Hmode|].
      split; [exact Hrel0|]. split; [exact Hok0|]. split; [exact Hfresh2|]. split; [exact Hmsg2|].
      split; [exact Hout2|]. split; [lia|].
      split; [intros bs off ua0 E1 E2; exfalso; exact (E2 Ea00)|].
      split; [intros bs off E1 E2; exfalso; exact (E2 Ea00)|].
      split; [exact (conj ART2 Herr2)|]. split; [exact FRS1|]. split; [exact SP1|]. split; [exact VS1|].
      split; [lia|]. split; [lia| exact LK1].
    + lia.
    + intros _. exact Hsz8.
  - (* gz_init failed: -1 *)
    change (-1 =? -1) with true. cbv iota. rewrite gret_mret.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _ _ cf1 mat_stable_true HC'p).
    { intros ms <-. eapply gc_w2f. all: first [exact FR2 | exact STK2 | exact MI2 | exact A | ul | lia]. }
    intros c2 HA2. exists Σ1.
    destruct (asta_unpin RT Σ1 (fun _ => True) _ _ c2 HA2) as [HA2' _].
    split; [| split; [exact FRS1| split; [cbn [fst]; lia
                                         | split; [exact SP1| split; [exact VS1| split; [lia| cbn [fst]; exact LK1]]]]]].
    apply (asta_mono RT Σ1 (fun _ => True) _ _ c2 HA2').
    intros ms (t0' & t1' & t2' & t3' & t4' & t5' & t6' & -> & STK3).
    rewrite <- ESP.
    apply (gcA_post Σ1 g0 (-1) st1 m2 t0' t1' t2' e1 e2 e3 e4 e5 e6 e7 t3' t4' t5' t6' F2 fc2);
      [ reflexivity | exact Hfc2 | exact Henv2e | exact Htp2 | exact Hlive2 | exact Hcl2 | exact Hcf2 | exact Hbd2
      | exact (Ltrans _ _ _ _ _ _ _ _ _ Fr1 Fr2) | exact (conj ART2 Herr2) | exact MI2 | exact STK3 | exact Hgf0
      | exact Hfresh2
      | exact Hmsg2 | exact Hout2 | | | right; reflexivity | intros Hg; exfalso; exact (Hg Hs0) | exact Epos0
      | exact Edir0 | intros Hg; exfalso; exact (Hg Hs0) | exact Ea00 | intros _; left; rewrite Esz0; exact Hs0 ].
    + unfold w_back. split; [exact Emd0|]. split; [exact Efd0|].
      split; [intros _ _; unfold src_ok, room_ok;
              split; [intros E; exfalso; exact (E Ea00)| intros _ E; exfalso; exact (E Ea00)]|].
      split; [intros [o Eo]; exists o; rewrite Esrc0; exact Eo|].
      intros _. left. rewrite Esz0. exact Hs0.
    + unfold gz_used. rewrite Epos0, Esk0, Eskp0. reflexivity.
Qed.

End Paths.

(** gz_comp once the buffers exist: [gz_comp_stmt2A]. *)
Theorem gz_comp_ok2A :
  gz_comp_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames wr_ok RT nstep fk_of C K phi.
Proof.
  unfold gz_comp_stmt2A, call_contract_Ar. intros g file flush ua Hfl Hmode Hfresh Hmsgok Houtok Hain Hsz.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as ([Hf Ha0] & Ha1 & Hwr & Hus & Hcell & Herr).
  pose proof Hf as [[Hfile _] _]. cbn in Hfile. subst file a0 a1.
  rewrite Hpc in HA.
  eapply implMA_mono.
  { eapply (gcA_entry_n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ (cr_compN C K phi g) 0).
    all: first [exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
               | exact Hf | exact Hmode | exact Hfl | exact Hwr | exact Hus | exact Hcell | exact HBs | exact Hfresh
               | exact Hmsgok | exact Houtok | exact Hain | exact Herr | exact Hfd | exact Hms | exact Hfc | exact HA
               | exact Hsz | unfold cr_compN; lia]. }
  intros r s' cf' (Σ' & HCq & FRS & CR & SP0 & VSH & LV & LK).
  exists Σ'. split; [| split; [exact FRS| split; [exact CR| split; [exact SP0| split; [exact VSH| split; [lia| exact LK]]]]]].
  eapply asta_mono; [exact HCq|]. intros ms' [Hp Ha]. split; [| exact Ha].
  eapply gc_post_mono; [| exact Hp].
  intros r0 s0' m0' a0' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & _ & H12).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 H12)))))))))).
Qed.

(** gz_comp in general (gz_init first when nothing is allocated): [gz_comp_stmtA]. *)
Theorem gz_comp_okA :
  gz_comp_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames wr_ok RT nstep fk_of cr_of lv_of C K phi PHI0.
Proof.
  unfold gz_comp_stmtA, call_contract_Ar. intros g file flush ua Hfl Hmode Hfresh Hmsgok Houtok Hain.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as ([Hf Ha0] & Ha1 & Hwr & Hus & Hcell & Herr).
  pose proof Hf as [[Hfile _] _]. cbn in Hfile. subst file a0 a1.
  rewrite Hpc in HA.
  pose proof Hres2 as (_ & Rlv).
  eapply implMA_mono.
  { destruct (Z.eq_dec (g_size g) 0) as [Hs0|Hsz].
    - eapply (gcA_entry_z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ
                (cr_compaN C K phi PHI0 (cr_of FGz_init) g) (lv_of FGz_comp)).
      all: first [exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
                 | exact Hf | exact Hmode | exact Hfl | exact Hwr | exact Hus | exact Hcell | exact HBs | exact Hfresh
                 | exact Hmsgok | exact Houtok | exact Hain | exact Herr | exact Hfd | exact Hms | exact Hfc | exact HA
                 | exact Hs0 | exact Rlv
                 | unfold cr_compaN, cr_alloc; rewrite (proj2 (Z.eqb_eq _ _) Hs0); unfold cr_compN; lia].
    - eapply (gcA_entry_n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ
                (cr_compaN C K phi PHI0 (cr_of FGz_init) g) (lv_of FGz_comp)).
      all: first [exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
                 | exact Hf | exact Hmode | exact Hfl | exact Hwr | exact Hus | exact Hcell | exact HBs | exact Hfresh
                 | exact Hmsgok | exact Houtok | exact Hain | exact Herr | exact Hfd | exact Hms | exact Hfc | exact HA
                 | exact Hsz
                 | unfold cr_compaN, cr_alloc; rewrite (proj2 (Z.eqb_neq _ _) Hsz); unfold cr_compN; lia]. }
  intros r s' cf' (Σ' & HCq & FRS & CR & SP0 & VSH & LV & LK).
  exists Σ'. split; [| split; [exact FRS| split; [exact CR| split; [exact SP0| split; [exact VSH| split; [exact LV| exact LK]]]]]].
  eapply asta_mono; [exact HCq|]. intros ms' [Hp Ha]. split; [| exact Ha].
  eapply gc_post_mono; [| exact Hp].
  intros r0 s0' m0' a0' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _ & H10 & H11 & H12).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H10 (conj H11 H12)))))))))).
Qed.
End Main.

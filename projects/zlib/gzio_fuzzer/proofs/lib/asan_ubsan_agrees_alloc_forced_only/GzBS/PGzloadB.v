(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGzloadB — gz_load's contract on gzio's both image (zlib 1.4)

    [gz_load_okB : GzBS/BLoadStmtB.gz_load_stmtB] at gz_load's entry (0x8d1bc, GzBS/PGzloadBW's walks), on the
    empty-file paths: [gz_load_ok_u] of projects/zlib/gzio_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/GzU/UPAvail.v in the runtime form: the walk to the read call, the read by
    [GzReadCallsB.read_eof_specA] (the buffer in a block the gz layer owns), the walk back; the handle after by
    [GzRFrame.gz_rel_hz]; [have] the one write between gz_load's sp and the caller's [spo]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzReadContractsB GzReadCallsB GzKeepB GzReadKitB WalkB KitB GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import BLoadStmtB PGzloadBW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variables (read_stack load_stack : Z).
Hypothesis Hls : 128 + RT_STACK <= load_stack /\ 128 + read_stack <= load_stack.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis READA : read_eof_specA gops read_stack addr env frame cl_live cl_frames RT nstep rd_eof.
(** 1.4: gz_load clears errno before its read (GzB/GzErrno14B's two laws, proved once by the instance).  The other
    new calls (strerror, gz_error(Z_ERRNO)) follow a failed read: [read_eof_specA]'s read returns 0. *)
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
Hypothesis law_errnoA : errno_write_lawA addr env frame.

Local Notation owned := (GzContracts.owned dblocks iblocks).

(* ------------------------------------------------------------------------- *)
(* The model and the handle after                                            *)
(* ------------------------------------------------------------------------- *)

(** gz_load's one read returned 0: [again] cleared (1.4), eof set, nothing read, 0. *)
Lemma gld_model_load : forall (g : G) len n s (Q : G * list Z * Z -> St -> config -> Prop) c,
  gfuel = S n ->
  implMA bsegs node nstep obsF (gsys_read gops (g_fd g) (Z.min len 1073741824)) s
    (fun a s' c' => a = (0, []) /\ implMA bsegs node nstep obsF (mret (set_eof 1 (set_again 0 g), [], 0)) s' Q c') c ->
  implMA bsegs node nstep obsF (gz_load gops gfuel g len) s Q c.
Proof using Hnobs gbind_mbind gret_mret.
  intros g len n s Q c Ef H. unfold gz_load. rewrite Ef. cbn [gz_load_loop].
  match goal with |- context [Z.min ?a ?b] =>
    replace (Z.min a b) with (Z.min len 1073741824) by (unfold GZ_MAXPUT, zlen; cbn [length Z.of_nat]; lia) end.
  unfold c_read.
  rewrite gbind_mbind. rewrite gbind_mbind.
  apply (implMA_bindK nstep Hnobs). apply (implMA_bindK nstep Hnobs).
  eapply implMA_mono; [exact H|]. intros a s' c' [-> Hk].
  cbv beta iota. replace (sys_failed 0) with false by reflexivity. cbv beta iota.
  rewrite gret_mret. apply (implMA_retF nstep). cbv beta iota.
  rewrite gret_mret. exact Hk.
Qed.

Lemma gld_er_eof : forall g : G, gz_er (Some g) -> g_mode g = GZ_READ -> gz_er (Some (set_eof 1 (set_again 0 g))).
Proof using.
  intros g H Hm g0 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  exact (conj H1 (conj H2 (conj H3 (conj (or_intror eq_refl) (conj H5 (conj H6 (conj H7 (conj H8
           (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14
           (conj (fun E => conj eq_refl (proj2 (H15 E))) eq_refl))))))))))))))).
Qed.

Lemma gld_ok_eof : forall g : G, gz_ok g -> gz_ok (set_eof 1 (set_again 0 g)).
Proof using.
  intros g (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 &
            H20 & H21 & H22 & H23 & H24 & Htl).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj _
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 _)))))))))))))))))))))))); cbn; try unfold in_int in *; lia.
Qed.

Lemma gld_fields_eof : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (set_eof 1 (set_again 0 g)) inp outp nxt start skip ni no how 1 past rst ao.
Proof using.
  intros g inp outp nxt start skip ni no how eof past rst ao (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) Hm.
  refine (conj H1 (conj H2 (conj H3 (conj _ (conj H5 (conj H6 (conj H7 (conj H8 _)))))))).
  - intros _. destruct (H4 Hm) as (E1 & E2 & _ & E4). exact (conj E1 (conj E2 (conj eq_refl E4))).
  - intros Hw. exfalso. change (g_mode g = GZ_WRITE) in Hw. rewrite Hm in Hw. unfold GZ_WRITE, GZ_READ in Hw.
    discriminate.
Qed.

Lemma gld_keeps_cells : forall K (m m' : mem) A cs lo hi, rw_cells bsegs m A cs -> keeps bsegs K m m' ->
  In (lo, hi) K -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi -> rw_cells bsegs m' A cs.
Proof using. intros K m m' A cs lo hi Hc Hk Hin H1 H2. exact (rw_cells_keeps K m m' A cs lo hi Hk Hin H1 H2 Hc). Qed.

Lemma gld_stk_keep : forall (m m' : mem) lo hi H cs,
  stk bsegs m lo hi -> rw_cells bsegs m' H cs ->
  (forall x : word, lo <= bv_unsigned x < hi -> outside [(H, H + Z.of_nat (cells_size cs))] (bv_unsigned x) ->
     m' x = m x) ->
  stk bsegs m' lo hi.
Proof using.
  intros m m' lo hi H cs (S0 & S1 & S) Hc E. pose proof (stk_of_rw_cells bsegs m' H cs Hc) as (T0 & T1 & T).
  split; [exact S0|]. split; [exact S1|]. intros a Ha.
  destruct (Z_lt_le_dec a H) as [L|L];
    [| destruct (Z_lt_le_dec a (H + Z.of_nat (cells_size cs))) as [L2|L2]; [apply T; lia|]];
    (assert (Ex : m' (wa a) = m (wa a))
       by (apply E; rewrite wa_unsigned by lia; [lia| cbn [outside]; split; [lia| exact I]]);
     destruct (S a Ha) as [W B]; split;
     [unfold wview in *; rewrite Ex; exact W| unfold mrd in *; rewrite Ex; exact B]).
Qed.

(** 1.4: [GzRFrame.gzm_away] / [gzz_away] for writes that may touch the state block's head (the ASan library's [gav_gzm_o] /
    [gav_gzz_o] of GzB/PGzavailB, copied: gz_load's [again] store is in the head). *)
Lemma gld_gzm_o : forall m m' (g : G) inp outp nxt start skip ni no how eof past rst ao W,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni -> s_ain (g_strm g) = 0 ->
  munch W m m' -> wmono bsegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) ->
  gz_mem bsegs addr dblocks iblocks m' g inp outp ni.
Proof using.
  intros m m' g inp outp nxt start skip ni no how eof past rst ao W Hf Hmem Ea Hmu Hwm HW.
  rewrite Forall_forall in HW.
  assert (Hown : forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) ->
            n = Z.of_nat (length bs) ->
            u8arr bsegs m (addr p) (gz_bytes bs) -> u8arr bsegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hin En [Hb Hw]. pose proof (HW _ Hin) as D. cbn [fst snd] in D. split.
    - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map.
      replace (Z.of_nat (length bs)) with (addr p + n - addr p) by lia. exact D.
    - eapply wr_at_transport; [exact Hw| exact Hwm]. }
  destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
  split; [|split; [|split; [|split]]].
  - intros Hs. destruct (Hfi Hs) as (p & Ep & ->).
    apply (Hown p (zlen (b_data (g_in g)))); [| unfold zlen; reflexivity| apply Hin; exact Hs].
    apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_in g)))). apply in_owned_in; [exact Hs| exact Ep].
  - intros Hol. destruct (Hfo Hol) as (p & Ep & ->).
    apply (Hown p (zlen (b_data (g_out g)))); [| unfold zlen; reflexivity| apply Hout; exact Hol].
    apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_out g)))).
    apply in_owned_out; [exact (proj1 Hol)| exact Ep].
  - rewrite Ea. intros Hc. exfalso. apply Hc. reflexivity.
  - apply (Hown (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity| exact Hpath].
    apply (in_fp addr (gz_owned dblocks iblocks g) (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
  - intros p bs Em. apply (Hown p (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity| apply (Hmsg p bs Em)].
    apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em).
Qed.

Lemma gld_gzz_o : forall m m' (g : G) ti to W,
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m' (addr (g_self g) + GZ_OFF_STRM) g ti to.
Proof using zrd_frame zri_frame.
  intros m m' g ti to W Hz Hmu Hwm Hpriv HW. rewrite Forall_forall in HW.
  unfold gz_zstate in Hz |- *.
  assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
            Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr l)).
  { intros l Hl. apply Forall_forall. intros iv Hiv. apply HW.
    unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
    apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
  destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
  - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
    cbn [cells_size csize]. unfold ZSTREAM_SIZE, ZSTREAM_PUB in Hpriv. exact Hpriv.
  - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
    eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| exact Hpriv|].
    apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
  - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
    eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| exact Hpriv|].
    apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_load                                                                   *)
(* ------------------------------------------------------------------------- *)

(** At any budget [cr], [lv] with [0 <= cr]: the walk spends no credit and adds no live chunk. *)
Theorem gz_load_ok_at : forall (cr : Z) (lv : nat), 0 <= cr ->
  gz_load_stmtB gops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames rd_eof
    RT nstep GLD load_stack O cr lv.
Proof using READA Hheap Halign Hnobs AF zri_frame zrd_frame Hzri Hzrd Hlaws client Hls read_stack gunr_munr gbind_mbind gret_mret law_errno_cellA law_errnoA.
  intros cr lv Hcrg.
  unfold gz_load_stmtB. intros g file Bf len H j no' ao' Hlen.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo spo Σ PMc cf Henv Hlv E1 E2 E3 HW HBin HBacc Hc0 HC HHal HHlo HHce HH1 HH2 Hlo Hsp Hfc
         Hfdo Hms HART Hcall Hceil Hfk Hcrb Hlvr HA.
  subst a1 a2 a3.
  destruct Hlv as ([Hf Ha0] & Hmd & Her & Hrok).
  pose proof Hls as [Hls1 Hls2].
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STKo.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (EUSP : bv_unsigned sp = usp) by reflexivity.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.
  assert (LO128 : lo <= usp - 128) by ul.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file a0.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  destruct (Her g eq_refl Hmd) as (Er_how & Er_dir & Er_ain & Er_eof & Er_have & Er_size & Er_want & Er_fd & Er_err &
                                   Er_z0 & Er_z1 & Er_mok & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as Hfields0.
  destruct Hfields as (Hfin & Hfout & Hfnxt & Hfrd & Hfrst & Hfskip & Hfni & Hfcomp).
  destruct (Hfrd Hmd) as (Est & Ehw & Eef & Eps).
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (af_live_range RT AF Σ m _ _ HART INA) as (HAp0 & HAe & _).
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  unfold GZ_STATE_SIZE in HAlo, Hhi.
  assert (HAh : addr (g_self g) + 248 < 2 ^ 47) by ul.
  pose proof (af_client_consts RT AF Σ m HART) as CC.
  (* the buffer: in a block the gz layer owns, so in a live chunk *)
  destruct HBin as (pb & kb & INb & Pb1 & Pb2).
  assert (INB : In (addr pb, kb) (rt_live RT Σ)).
  { rewrite Forall_forall in Hlive. exact (Hlive (pb, kb) INb). }
  pose proof (af_live_range RT AF Σ m _ _ HART INB) as (HBp0 & HBpe & _).
  (* have: stack below the ceiling, addressable in every memory the runtime accepts *)
  assert (ACCS : forall m' : mem, ART RT Σ m' -> acc bsegs m' H 4)
    by (intros m' HA'; exact (af_acc_stack RT AF Σ m' H 4 HA' HHlo HHce)).
  assert (HHt : H + 4 <= USTACK_TOP) by (unfold rt_ceil, USTACK_TOP in *; lia).
  (* errno's cell (1.4) *)
  assert (ETP : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; lia).
  destruct (law_errno_cellA _ _ _ _ _ _ _ Henv0 Htp) as ([ev ER] & TP1 & TP2 & TPO).
  rewrite ETP in ER, TP2, TPO.
  change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in TPO.
  pose proof (proj1 (Forall_forall _ _) TPO _ (in_gzfp_self addr dblocks iblocks g)) as TP3. cbn [fst snd] in TP3.
  unfold GZ_STATE_SIZE in TP3.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  destruct (Nat.eq_dec gfuel 0) as [Egf|Ngf].
  { unfold gz_load. rewrite Egf. cbn [gz_load_loop]. rewrite gunr_munr. apply implMA_unr. }
  apply (gld_model_load g len (Nat.pred gfuel)); [clear - Ngf; lia|].
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-.
    exact (gldB_wtoread RT AF (addr (g_self g)) (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g)
             (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start past (g_level g)
             (g_strategy g) rst skip (g_seek g) (msg_addr addr g) (pad0_14 g pad0) pad1 HAp0 HA8 HAh
             Σ usp lo eof (g_err g) H Bf len j ev
             ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             HART LOW INA ST0 LO128 USPH LOS HAlo CC Hhead HC HHal HH1 ltac:(unfold rt_ceil in HHce; lia) ACCS
             Htp ER TP2 TP3 Hlen ltac:(ul) ltac:(ul) ltac:(lia) MI). }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & (m1 & u0 & u1 & u2 & x9 & b3 & b4 & b5 & b6 & b7 & x18 & x19 & x20 &
                                                     x21 & x22 & x24 & x25 & x26 & x27 & u3 & u4 & u5 & u6 & w0 & w8 & w16 &
                                                     -> & FR1 & STK1 & GH1 & HC1 & ER1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  assert (AM1 : forall m', munch [(usp - 128, usp); (H, H + 4); (addr (g_self g), addr (g_self g) + 136);
                                  (TP_A + -164, TP_A + -160)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HART LOW MU' WM').
    apply wclient_cons; [intros xw Hxw; left; ul|]. apply wclient_cons; [intros xw Hxw; left; ul|].
    apply wclient_cons; [intros xq9 Hx; right; right; left; exists (addr (g_self g)), 248; split; [exact INA| lia] |].
    apply wclient_cons; [intros xq9 Hx; right; left; apply errA_static; unfold TP_A in *; lia | apply wclient_nil]. }
  pose proof (AM1 m1 MU1 WM1) as ART1.
  assert (ESP1 : bv_unsigned (wz (usp + -128)) = usp + -128) by (apply unsigned_lit; ul).
  (* env at the pushed sp and the caller's frame: the walk wrote the free stack, the handle's head and errno *)
  assert (LOSP : lo <= bv_unsigned (wz (usp + -128)) <= bv_unsigned spo) by (rewrite ESP1; lia).
  destruct (law_errnoA c s m m1 (owned (Some g)) spo (wz (usp + -128)) tp lo Henv0 Htp LOSP) as [Henv1x Fr1].
  { rewrite ETP. eapply munch_weaken; [|exact MU1]. intros xq9 Hx. cbn [outside] in Hx |- *.
    destruct Hx as (Hx1 & Hx2 & Hx3).
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx3.
    pose proof (outside_in _ _ _ _ Hx3 (in_gzfp_self addr dblocks iblocks g)) as Hn. unfold GZ_STATE_SIZE in Hn.
    split; [clear - Hx1 LO128 HH1 HH2 EUSP; lia| split; [clear - Hx1 LO128 HH1 HH2 EUSP; lia|
      split; [clear - Hn; lia| split; [clear - Hx2; lia| exact I]]]]. }
  { exact WM1. }
  { exact MI1. }
  { exists (wz 0). rewrite ETP. exact ER1. }
  assert (Henv1 : env_A addr env cl_live cl_frames RT Σ c s m1 (owned (Some g)) (wz (usp + -128)) tp lo).
  { split; [exact Henv1x| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| exact Hcf]]]]. }
  (* what the walk kept: the owned blocks (below lo, apart from the head's first 136 bytes but the head) *)
  assert (HWo : Forall (fun iv => disjoint_from [(usp - 128, usp); (H, H + 4); (addr (g_self g), addr (g_self g) + 136);
                                                (TP_A + -164, TP_A + -160)] (fst iv) (snd iv - fst iv))
                       (fp_of addr (gz_owned dblocks iblocks g))).
  { apply Forall_forall. intros iv Hiv.
    pose proof (in_gzfp_owned addr dblocks iblocks g _ Hiv) as Hiv'.
    pose proof (proj1 (Forall_forall _ _) HHB _ Hiv') as B1.
    pose proof (proj1 (Forall_forall _ _) TPO _ Hiv') as B2.
    cbv beta in B1, B2.
    pose proof (owned_sep_hz addr dblocks iblocks g iv Hdisj Hiv) as B3. unfold hz_iv in B3.
    cbn [disjoint_from] in B3 |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in B3. destruct B3 as [B3 _].
    split; [clear - B1 LO128; lia| split; [clear - B1 LO128 HH1; lia| split; [clear - B3; lia| split; [clear - B2; lia| exact I]]]]. }
  assert (Hmem1 : gz_mem bsegs addr dblocks iblocks m1 g inp outp ni).
  { eapply gld_gzm_o; [exact Hfields0| exact Hmem| exact Er_ain| exact MU1| exact WM1| exact HWo]. }
  assert (HWin : wr_at bsegs m1 Bf (Z.min len 1073741824)).
  { destruct HW as (W0 & W1 & W). split; [lia|]. split; [lia|]. intros i Hi. apply WM1. apply W. lia. }
  pose proof (af_acc_live RT AF Σ m1 _ _ ART1 INB) as (_ & ACCb).
  pose proof (READA (owned (Some g)) (g_fd g) Bf (Z.min len 1073741824) ltac:(lia) ltac:(lia)) as RD.
  unfold call_contract_A in RD.
  eapply implMA_mono.
  { eapply RD.
    - exact Henv1.
    - cbv beta. split; [exact (Hrok g eq_refl Hmd)| split; [exact HWin| split; [reflexivity|
        split; [reflexivity| split; [reflexivity|]]]]].
      left. exists pb, kb. split; [exact INb| lia].
    - cbv beta. constructor; [| constructor]. intros _. split; [exact (acc_sub bsegs m1 (addr pb) kb Bf (Z.min len 1073741824) ACCb ltac:(lia) ltac:(lia))|].
      left. exists (addr pb), kb. split; [exact INB| lia].
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfdo).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART1.
    - unfold call_ok. rewrite ESP1. split; [exact STK1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1. lia.
    - lia.
    - lia.
    - lia.
    - exact HA1. }
  intros r s' cf' (Σ2 & HRx & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
  destruct (ASTA_unpack RT Σ2 _ _ cf' HRx) as (ms' & (Hpost & Haft) & HRx'). clear HRx.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & (Er & Ee0 & Hrd2)).
  subst r e0. split; [reflexivity|].
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HRx' by (unfold GLD_RD; lia).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2).
  assert (INA2 : In (addr (g_self g), 248) (rt_live RT Σ2)) by (inversion Hlive2; assumption).
  change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hk2.
  (* what the read kept: the handle's head (owned), gz_load's frame and the caller's (above read's sp) *)
  pose proof (gld_keeps_cells _ _ _ _ _ _ _ GH1 Hk2 (in_gzfp_self addr dblocks iblocks g)) as GH2.
  rewrite gz_head_size in GH2. unfold GZ_STATE_SIZE in GH2. specialize (GH2 ltac:(lia) ltac:(lia)).
  assert (ABOVE : forall yq : word, usp + -128 <= bv_unsigned yq -> m2 yq = m1 yq).
  { intros yq Hyq. apply (Labove c s s' m1 m2 (wz (usp + -128)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  pose proof (rw_cells_agree_nw bsegs m1 m2 _ _ FR1 (fun yq Hyq => ABOVE yq (proj1 Hyq))) as FR2.
  pose proof (rw_cells_agree_nw bsegs m1 m2 _ _ HC1
                (fun yq Hyq => ABOVE yq ltac:(cbn [cells_size csize] in Hyq; lia))) as HC2.
  assert (Hmem2 : gz_mem bsegs addr dblocks iblocks m2 g inp outp ni).
  { eapply gzm_keeps; [exact Hfields0| exact Hmem1| exact Er_ain| exact Hk2]. }
  assert (Hz1' : gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m1 (addr (g_self g) + GZ_OFF_STRM) g ti to).
  { eapply gld_gzz_o; [exact Hz| exact MU1| exact WM1| | exact HWo].
    unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. cbn [disjoint_from].
    unfold GZ_STATE_SIZE in *. split; [clear - HAlo LO128; lia| split; [clear - HAlo LO128 HH1; lia| split; [clear - HAp0; lia| split; [clear - TP3; lia| exact I]]]]. }
  assert (Hz2 : gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m2 (addr (g_self g) + GZ_OFF_STRM) g ti to).
  { eapply gzz_keeps; [exact Hzrd| exact Hzri| exact Hz1'| exact Hk2]. }
  (* gz_load after the read: eof = 1, return 0 *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
            (asta_pin RT Σ2 _ _ cf' HRx')).
  { intros ms <-.
    exact (gldB_wafter RT AF (addr (g_self g)) (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g)
             (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start past (g_level g)
             (g_strategy g) rst skip (g_seek g) (msg_addr addr g) (pad0_14 g pad0) pad1 HAp0 HA8 HAh
             Σ2 usp lo eof (g_err g) w0 w8 w16 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp v0 v1 v2 x9 e1 e2 e3 e4 e5 e6 e7
             x18 x19 x20 x21 x22 x24 x25 x26 x27 v3 v4 v5 v6 F2 fc2 m2
             ART2 LOW2 INA2 FR2 STK2 LO128 USPH LOS HAlo GH2 MI2). }
  intros c6 HA6. exists Σ2.
  destruct (asta_unpin RT Σ2 (fun _ => True) (cfg_model cf') _ c6 HA6) as [HA6' _].
  split; [| split; [exact FRS2| split; [lia| split; [exact SP2| split; [exact VS2| split; [lia| exact LK2]]]]]].
  apply (asta_mono RT Σ2 (fun _ => True) _ _ c6 HA6').
  intros ms (w0' & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 & STK3 & GH3).
  (* env: the eof store is the handle's own; then gz_load's frame pops, then back to the caller's sp *)
  assert (MU3' : munch ((lo, bv_unsigned (wz (usp + -128))) :: fp_of addr (owned (Some g))) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [_ Hxq].
    split; [|exact I]. change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hxq.
    pose proof (outside_in _ _ _ _ Hxq (in_gzfp_self addr dblocks iblocks g)) as Hn. unfold GZ_STATE_SIZE in Hn. clear - Hn; lia. }
  destruct (Lown c s' m2 m3 _ _ tp lo Henv2a MU3' WM3 MI3) as [Henv3 Hfr3].
  (* m3 against m between gz_load's sp and the caller's: only [have] changed *)
  assert (KEEP : forall xq : word, usp <= bv_unsigned xq < bv_unsigned spo ->
                   outside [(H, H + 4)] (bv_unsigned xq) -> m3 xq = m xq).
  { intros xq Hx Ho. rewrite MU3 by (cbn [outside]; split; [lia| exact I]).
    rewrite ABOVE by lia. apply MU1. cbn [outside] in Ho |- *. destruct Ho as [Ho _].
    split; [clear - Hx; lia| split; [clear - Ho; lia| split; [clear - Hx HAlo LO128; lia| split; [clear - Hx TP2 LO128; lia| exact I]]]]. }
  assert (HC3 : rw_cells bsegs m3 H [C4 (wz 0)]).
  { apply (rw_cells_agree_nw bsegs m2 m3 _ _ HC2). intros xq Hxq. apply MU3. cbn [outside]. split; [|exact I].
    cbn [cells_size csize] in Hxq. lia. }
  assert (STKt : stk bsegs m3 (bv_unsigned (wz (usp + -128))) (bv_unsigned spo)).
  { rewrite ESP1. apply (stk_merge bsegs m3 (usp + -128) usp (bv_unsigned spo)); [| | lia].
    - destruct (stk_split bsegs m3 lo (usp + -128) usp STK3 ltac:(lia)) as [_ Sl]. exact Sl.
    - destruct (stk_split bsegs m lo usp (bv_unsigned spo) STKo ltac:(lia)) as [_ Su].
      eapply gld_stk_keep; [exact Su| exact HC3|]. intros xq Hx Ho. apply KEEP; [lia|].
      cbn [cells_size csize Z.of_nat] in Ho. exact Ho. }
  pose proof (Lpop c s' m3 _ spo (wz (usp + -128)) tp lo s m _ Henv3 Henv0 ltac:(rewrite ESP1; lia) STKt) as Henv4.
  (* frame at the caller's sp: the walk's writes (law_errnoA), the read, the eof store *)
  pose proof (Lmono c s s' m1 m2 spo (wz (usp + -128)) [] ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun _ _ => I)) as Fr2.
  pose proof (Lmono c s' s' m2 m3 spo (wz (usp + -128)) [] ERRNO_IV Hfr3 ltac:(rewrite ESP1; lia) (fun _ _ => I)) as Fr3.
  assert (Fr1E : frame c s s m m1 spo ERRNO_IV) by (unfold ERRNO_IV; rewrite ETP in Fr1; exact Fr1).
  assert (ART3 : ART RT Σ2 m3).
  { apply (ART_of_munch RT AF Σ2 m2 m3 _ lo ART2 LOW2 MU3 WM3).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists (addr (g_self g)), 248.
    split; [exact INA2| lia]. }
  (* the z_stream's public part: away from gz_load's writes, kept by the read *)
  assert (ZP1 : rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact Hzs| exact MU1| exact WM1|]. rewrite zs_head_size. cbn [disjoint_from].
    unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE in *.
    split; [clear - HAlo LO128; lia| split; [clear - HAlo LO128 HH1; lia| split; [clear - HAp0; lia| split; [clear - TP3; lia| exact I]]]]. }
  pose proof (gld_keeps_cells _ _ _ _ _ _ _ ZP1 Hk2 (in_gzfp_self addr dblocks iblocks g)) as ZP2.
  rewrite zs_head_size in ZP2. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in ZP2.
  specialize (ZP2 ltac:(lia) ltac:(lia)).
  assert (ZP3 : rw_cells bsegs m3 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZP2| exact MU3| exact WM3|]. rewrite zs_head_size. cbn [disjoint_from].
    unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I]. }
  (* the D form: the caller's next_out / avail_out words, away from every write but the read's (which keeps the
     owned blocks) *)
  assert (Hc1 : rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM + 24) [C8 (wz no'); C4 (wz ao')]).
  { eapply rw_cells_transport; [exact Hc0| exact MU1| exact WM1|].
    change (Z.of_nat (cells_size [C8 (wz no'); C4 (wz ao')])) with 12. cbn [disjoint_from].
    unfold GZ_OFF_STRM, GZ_STATE_SIZE in *.
    split; [clear - HAlo LO128; lia| split; [clear - HAlo LO128 HH1; lia| split; [clear - HAp0; lia| split; [clear - TP3; lia| exact I]]]]. }
  pose proof (gld_keeps_cells _ _ _ _ _ _ _ Hc1 Hk2 (in_gzfp_self addr dblocks iblocks g)) as Hc2.
  change (Z.of_nat (cells_size [C8 (wz no'); C4 (wz ao')])) with 12 in Hc2.
  unfold GZ_STATE_SIZE, GZ_OFF_STRM in Hc2. specialize (Hc2 ltac:(lia) ltac:(lia)).
  assert (Hc3 : rw_cells bsegs m3 (addr (g_self g) + GZ_OFF_STRM + 24) [C8 (wz no'); C4 (wz ao')]).
  { eapply rw_cells_transport; [exact Hc2| exact MU3| exact WM3|].
    change (Z.of_nat (cells_size [C8 (wz no'); C4 (wz ao')])) with 12. cbn [disjoint_from].
    unfold GZ_OFF_STRM. split; [lia| exact I]. }
  do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc2|].
  split; [split; [exact Henv4| split; [exact Htp2| split; [exact Hlive2| split; [exact Hcl2| exact Hcf2]]]]|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Fr1E Fr2) Fr3)|].
  split; [exact KEEP|].
  split; [reflexivity|]. split; [reflexivity|].
  split.
  - unfold rd_after. split; [|split; [exact (gld_er_eof g Her Hmd)| intros g0 E _; injection E as <-; exact Hrd2]].
    split; [split; [reflexivity|]|].
    + rewrite (pad0_ag_14 g pad0 0 L16) in GH3.
      refine (gz_rel_hz bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                m2 m3 g (set_eof 1 (set_again 0 g)) nxt inp outp start skip ni ni no ti to how 1 past rst ao pad0 pad1
                p1 p2 nxt start skip no how eof past rst ao Hfields0 Hmem2 Hz2 Hdisj Hrng _ WM3 GH3 ZP3
                (gld_fields_eof g inp outp nxt start skip ni no how eof past rst ao Hfields0 Hmd)
                Er_ain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      eapply munch_weaken; [|exact MU3]. intros xq Hxq. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hxq.
      cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _]. split; [clear - Hxq; lia| exact I].
    + intros g0 E. injection E as <-. split; [exact (gld_ok_eof g Hgok)| split; assumption].
  - split; [exact HC3|]. split; [exact Hc3|].
    cbn [ms_mem]. split; [exact ART3| split; [exact MI3| exact STK3]].
Qed.

Theorem gz_load_okB : forall (cr : Z) (lv : nat), 0 <= cr ->
  gz_load_stmtB gops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames rd_eof
    RT nstep GLD load_stack O cr lv.
Proof using READA Hheap Halign Hnobs AF zri_frame zrd_frame Hzri Hzrd Hlaws client Hls read_stack gunr_munr gbind_mbind gret_mret law_errno_cellA law_errnoA.
  exact gz_load_ok_at.
Qed.
End Main.

(* SPDX-License-Identifier: MIT *)
(** * GzU.UPAvail — U4: gz_load's and gz_avail's contracts on gzio's UBSan image ([usegs]), the
    empty-file paths, from GzR.PAvail

    [UReadStmts.gz_load_stmt_u] from [URAvail]'s gz_load segments and the callee [UReadCalls.read_eof_spec];
    [GzReadContracts.gz_avail_stmt] at [usegs] from [URAvail]'s gz_avail segments and [gz_load_stmt_u].  The section
    hypotheses are [GzR.PAvail]'s (ported in [UPAvailKit]), with the stack budgets of gz_load and read, and
    [law_owned_align] (UBSan checks the state's alignment: [UTrap.handle_align]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzReadCalls GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UReadCalls UGiPcs UPAvailKit URAvail
  UReadStmts UErrno14.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** A stack range whose bytes did not change but in one run of cells, which is still there. *)
Lemma ua_stk_keep : forall (m m' : mem) lo hi H cs,
  stk usegs m lo hi -> rw_cells usegs m' H cs ->
  (forall x : word, lo <= bv_unsigned x < hi -> outside [(H, H + Z.of_nat (cells_size cs))] (bv_unsigned x) ->
     m' x = m x) ->
  stk usegs m' lo hi.
Proof.
  intros m m' lo hi H cs (S0 & S1 & S) Hc E. pose proof (stk_of_rw_cells usegs m' H cs Hc) as (T0 & T1 & T).
  split; [exact S0|]. split; [exact S1|]. intros a Ha.
  destruct (Z_lt_le_dec a H) as [L|L];
    [| destruct (Z_lt_le_dec a (H + Z.of_nat (cells_size cs))) as [L2|L2]; [apply T; lia|]];
    (assert (Ex : m' (wa a) = m (wa a))
       by (apply E; rewrite wa_unsigned by lia; [lia| cbn [outside]; split; [lia| exact I]]);
     destruct (S a Ha) as [W B]; split;
     [unfold wview in *; rewrite Ex; exact W| unfold mrd in *; rewrite Ex; exact B]).
Qed.

Lemma ua_wr_at_sub : forall (m : mem) a n k, wr_at usegs m a n -> 0 <= k <= n -> wr_at usegs m a k.
Proof. intros m a n k (H0 & H1 & H) Hk. split; [lia|]. split; [lia|]. intros i Hi. apply H. lia. Qed.

Lemma ua_sp32_mod : forall x, x mod 16 = 0 -> (x - 32) mod 16 = 0.
Proof. intros x H. rewrite <- (Z.mod_add (x - 32) 2 16) by lia. replace (x - 32 + 2 * 16) with x by lia. exact H. Qed.

Lemma ua_sp20_mod : forall x, x mod 16 = 0 -> (x - 20) mod 4 = 0.
Proof.
  intros x H. assert (E : x = 16 * (x / 16)) by (pose proof (Z.div_mod x 16 ltac:(lia)); lia).
  rewrite E. replace (16 * (x / 16) - 20) with ((4 * (x / 16) - 5) * 4) by lia. apply Z.mod_mul. lia.
Qed.

Section Avail.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variables (read_stack load_stack : Z).
Hypothesis Hrs : 16 <= read_stack.
Hypothesis Hls : 64 + read_stack <= load_stack.
Hypothesis Hsa : 32 + load_stack <= stack_of FGz_avail.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x3fae0 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis READ : read_eof_spec usegs gops read_stack addr env frame rd_eof.
(** 1.4: errno's cell (musl: tp - 164) and the laws about it ([UErrno14]); gz_load stores 0 into it. *)
Hypothesis law_errno_cell : errno_cell_lawU addr env.
Hypothesis law_errno : errno_write_lawU addr env frame.
Hypothesis law_errno_ptr : errno_ptr_lawU env.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rres := (rd_res usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma ua_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof using gbind_mbind. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma ua_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

(** gz_load's one read returned 0: eof set, nothing read, 0. *)
Lemma ua_model_load : forall (g : G) len n s (Q : G * list Z * Z -> St -> machine_state -> Prop) ms,
  gfuel = S n ->
  implM usegs (gsys_read gops (g_fd g) (Z.min len GZ_MAXPUT)) s
    (fun a s' ms' => a = (0, []) /\ evt usegs (Q (set_eof 1 (set_again 0 g), [], 0) s') ms') ms ->
  implM usegs (gz_load gops gfuel g len) s Q ms.
Proof using gbind_mbind gret_mret.
  intros g len n s Q ms Ef H. unfold gz_load. rewrite Ef. cbn [gz_load_loop].
  match goal with |- context [Z.min ?a ?b] =>
    replace (Z.min a b) with (Z.min len GZ_MAXPUT) by (unfold zlen; cbn [length Z.of_nat]; lia) end.
  unfold c_read.
  apply ua_implM_gbind'. apply ua_implM_gbind'.
  eapply implM_mono; [exact H|]. intros a s' ms' [-> Hev].
  cbv beta iota. replace (sys_failed 0) with false by reflexivity. cbv beta iota.
  apply ua_implM_gret. apply evt_done. cbv beta iota.
  apply ua_implM_gret. exact Hev.
Qed.

(** gz_avail with nothing pending, no error and no eof: gz_load(state, in, size), then what it returned. *)
Lemma ua_model_avail : forall (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_eof g = 0 -> s_ain (g_strm g) = 0 ->
  implM usegs (gz_load gops gfuel g (g_size g)) s
    (fun r s' ms' => r = (set_eof 1 (set_again 0 g), [], 0) /\ evt usegs (Q (pa_after g, 0) s') ms') ms ->
  implM usegs (gz_avail gops gfuel g) s Q ms.
Proof using gbind_mbind gret_mret.
  intros g s Q ms He Eeof Eain H. unfold gz_avail.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:E1.
  { exfalso. destruct He as [He|He]; rewrite He in E1; cbv in E1; discriminate E1. }
  destruct (negb (g_eof g =? 0)) eqn:E2.
  { exfalso. rewrite Eeof in E2. cbv in E2. discriminate E2. }
  cbv zeta. rewrite Eain. replace (negb (0 =? 0)) with false by reflexivity. cbv beta iota.
  rewrite Z.sub_0_r.
  apply ua_implM_gbind'. eapply implM_mono; [exact H|]. intros r s' ms' [-> Hev].
  cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv beta iota.
  apply ua_implM_gret. eapply evt_mono; [exact Hev|]. intros ms2 HQ. rewrite <- pa_after_eq in HQ. exact HQ.
Qed.

(* ------------------------------------------------------------------------- *)
(* The handle after gz_load                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma ua_er_eof : forall g : G, gz_er (Some g) -> g_mode g = GZ_READ -> gz_er (Some (set_eof 1 (set_again 0 g))).
Proof using.
  intros g H Hm g0 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  exact (conj H1 (conj H2 (conj H3 (conj (or_intror eq_refl) (conj H5 (conj H6 (conj H7 (conj H8
           (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14
           (conj (fun E => conj eq_refl (proj2 (H15 E))) eq_refl))))))))))))))).
Qed.

Lemma ua_ok_eof : forall g : G, gz_ok g -> gz_ok (set_eof 1 (set_again 0 g)).
Proof using.
  intros g (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 &
            H20 & H21 & H22 & H23 & H24 & Htl).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj _
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj _ (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 _)))))))))))))))))))))))); cbn; try unfold in_int in *; lia.
Qed.

Lemma ua_fields_eof : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (set_eof 1 (set_again 0 g)) inp outp nxt start skip ni no how 1 past rst ao.
Proof using.
  intros g inp outp nxt start skip ni no how eof past rst ao (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) Hm.
  refine (conj H1 (conj H2 (conj H3 (conj _ (conj H5 (conj H6 (conj H7 (conj H8 H9)))))))).
  intros _. destruct (H4 Hm) as (E1 & E2 & _ & E4). exact (conj E1 (conj E2 (conj eq_refl E4))).
Qed.

(** 1.4: [GzRFrame.gzm_away] / [gzz_away] for writes that may touch the state block's head (gz_load's [again]
    store): only what the handle owns past its state block, and the stream's private bytes, must be missed. *)
Lemma ua_gzm_o : forall m m' (g : G) inp outp nxt start skip ni no how eof past rst ao W,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni -> s_ain (g_strm g) = 0 ->
  munch W m m' -> wmono usegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) ->
  gz_mem usegs addr dblocks iblocks m' g inp outp ni.
Proof using zrd_frame zri_frame.
  intros m m' g inp outp nxt start skip ni no how eof past rst ao W Hf Hmem Ea Hmu Hwm HW.
  rewrite Forall_forall in HW.
  assert (Hown : forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) ->
            n = Z.of_nat (length bs) ->
            u8arr usegs m (addr p) (gz_bytes bs) -> u8arr usegs m' (addr p) (gz_bytes bs)).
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

Lemma ua_gzz_o : forall m m' (g : G) ti to W,
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  munch W m m' -> wmono usegs m m' ->
  disjoint_from W (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m' (addr (g_self g) + GZ_OFF_STRM) g ti to.
Proof using zrd_frame zri_frame zrd_keeps zri_keeps.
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

(** [gz_load_stmt_u] with the z_stream head's next_out / avail_out words kept (gz_avail's d-form needs them). *)
Lemma ua_load_okC : forall (no0 ao0 : Z) (g : G) (file Bf len H : Z) (j : list byte),
  0 <= len < 2 ^ 31 ->
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (spo : word),
  env c s m (own (Some g)) spo tp lo ->
  rd_live usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g file s m a0 ->
  a1 = wz Bf -> a2 = wz len -> a3 = wz H ->
  wr_at usegs m Bf len -> Bf < 2 ^ 63 -> rw_cells usegs m H [CB 4 j] -> H mod 4 = 0 ->
  bv_unsigned sp <= H -> H + 4 <= bv_unsigned spo ->
  lo <= bv_unsigned sp - load_stack -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  rw_cells usegs m (file + GZ_OFF_STRM + 24) [C8 (wz no0); C4 (wz ao0)] ->
  implM usegs (gz_load gops gfuel g len) s
    (fun r s' ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
       ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F' (ret_pc ra) fc' None m' (seg_rom usegs)
       /\ frm0 fc'
       /\ env c s' m' (own (Some (fst (fst r)))) spo tp lo
       /\ frame c s s' m m' spo []
       /\ (forall x : word, bv_unsigned sp <= bv_unsigned x < bv_unsigned spo -> outside [(H, H + 4)] (bv_unsigned x) ->
           m' x = m x)
       /\ r = (set_eof 1 (set_again 0 g), [], 0) /\ a0 = wz 0
       /\ rd_after usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof file
            (Some (set_eof 1 (set_again 0 g))) s' m'
       /\ rw_cells usegs m' H [C4 (wz 0)]
       /\ rw_cells usegs m' (file + GZ_OFF_STRM + 24) [C8 (wz no0); C4 (wz ao0)])
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_LOAD_PC_U) fc None m (seg_rom usegs)).
Proof using READ zri_keeps zrd_keeps zri_frame zrd_frame law_below law_img LAWS client Halign Hls Hrs read_stack gunr_munr gbind_mbind gret_mret law_errno_cell law_errno law_errno_ptr.
  intros no0 ao0 g file Bf len H j Hlen.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo spo Henv Hlive E1 E2 E3 HW HB63 HC HHal HH1 HH2 Hlo Hsp Hfc Hcells0.
  subst a1 a2 a3.
  destruct Hlive as ([Hf Ha0] & Hmode & Her & Hrok).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (Her g eq_refl Hmode) as (Ehow & Edir & Eain & Heof & Hhave & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STKo.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hspo63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof (handle_align addr dblocks iblocks env Halign c s m g spo tp lo Henv) as HAal.
  assert (Hsp48 : lo <= bv_unsigned sp - 64) by lia.
  destruct (stk_split usegs m lo (bv_unsigned sp) (bv_unsigned spo) STKo ltac:(lia)) as [STK STKu].
  pose proof Hgok as Hgok0.
  destruct Hgok as (_ & _ & _ & _ & Hfdr & Hszr & Hwr & _ & _ & _ & Heofr & _ & _ & _ & _ & _ & _ & Herrr & _).
  unfold in_int in *.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as Hfields0.
  destruct Hfields as (Hfin & Hfout & Hfnxt & Hfrd & Hfrst & Hfskip & Hfni & Hfcomp & Hfx).
  destruct (Hfrd Hmode) as (Est & Ehw & Eef & Eps).
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  destruct (law_errno_cell _ _ _ _ _ _ _ Henv) as ([ev ER] & TQ1 & TQ2 & TPO).
  destruct (law_errno_ptr _ _ _ _ _ _ _ Henv) as [TP4 TP5].
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in TPO.
  pose proof (proj1 (Forall_forall _ _) TPO _ (in_gzfp_self addr dblocks iblocks g)) as TP3. cbn [fst snd] in TP3.
  destruct (pa_nat_cases gfuel) as [Egf | [n Egf]].
  { unfold gz_load. rewrite Egf. cbn [gz_load_loop]. rewrite gunr_munr. apply implM_unr. }
  apply (ua_model_load g len n); [exact Egf|].
  eapply implM_evt.
  { eapply gld_to_read with (A := addr (g_self g)) (lo := lo) (eof := eof) (err := g_err g)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
      (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (msg := msg_addr addr g)
      (pad0 := pad0_14 g pad0) (pad1 := pad1) (H := H) (Bf := Bf) (len := len) (j := j) (ev := ev);
      first [exact Hhead | exact HC | exact STK | exact MI | exact HAal | exact HHal | exact ER | exact TP4 | exact TP5
            | exact TQ2 | exact TP3 | destruct HW as (? & ? & _); lia]. }
  intros ms1 Hat. unfold gld_at_read in Hat.
  destruct Hat as (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & x21 & u3 & u4 & u5 & u6 & m1 & j1 &
                   -> & FR & STK1 & GH1 & HC1 & ER1 & MU1 & WM1 & MI1).
  assert (Hsp' : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp - 64) by (rewrite unsigned_lit by lia; lia).
  assert (HWo : Forall (fun iv => disjoint_from [(bv_unsigned sp - 64, bv_unsigned sp); (H, H + 4);
                                                (addr (g_self g), addr (g_self g) + 136);
                                                (bv_unsigned tp + -164, bv_unsigned tp + -160)] (fst iv) (snd iv - fst iv))
                       (fp_of addr (gz_owned dblocks iblocks g))).
  { apply Forall_forall. intros iv Hiv.
    pose proof (in_gzfp_owned addr dblocks iblocks g _ Hiv) as Hiv'.
    pose proof (proj1 (Forall_forall _ _) Hbelow _ Hiv') as B1.
    pose proof (proj1 (Forall_forall _ _) TPO _ Hiv') as B2.
    cbv beta in B1, B2.
    pose proof (owned_sep_hz addr dblocks iblocks g iv Hdisj Hiv) as B3. unfold hz_iv in B3.
    cbn [disjoint_from] in B3 |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in B3. destruct B3 as [B3 _].
    split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
  assert (MU1o : munch ((lo, bv_unsigned spo) :: (bv_unsigned tp + -164, bv_unsigned tp + -160) :: fp_of addr (own (Some g))) m m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (Hx1 & Hx2 & Hx3).
    change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx3.
    pose proof (outside_in _ _ _ _ Hx3 (in_gzfp_self addr dblocks iblocks g)) as Hn. unfold GZ_STATE_SIZE in Hn.
    (* prune p1: was 970 s with the whole context in lia *)
    clear - Hx1 Hx2 Hn HH1 HH2 Hsp48 Hsp'.
    split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
  destruct (law_errno c s m m1 (own (Some g)) spo (wz (bv_unsigned sp + -64)) tp lo Henv
              ltac:(rewrite Hsp'; lia) MU1o WM1 MI1 (ex_intro _ (wz 0) ER1)) as [Henv1 Fr1].
  pose proof (READ (own (Some g)) (g_fd g) Bf (Z.min len GZ_MAXPUT) ltac:(lia) ltac:(unfold GZ_MAXPUT; lia)) as RD.
  unfold call_contract in RD.
  eapply implM_mono.
  { change (wz GI_READ) with (wz GZC_READ).
    eapply RD; [exact Henv1| | rewrite Hsp'; lia| rewrite Hsp'; lia| exact Hfc].
    cbv beta. split; [exact (Hrok g eq_refl Hmode)|].
    split; [| split; [reflexivity| split; reflexivity]].
    eapply ua_wr_at_sub; [eapply wr_at_transport; [exact HW| exact WM1]| unfold GZ_MAXPUT; lia]. }
  intros r s' ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Er & Ec0 & Hrd2).
  subst r c0. split; [reflexivity|].
  rewrite ret_pc_even by (unfold PC_GLD_READ_RET; lia).
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hk2.
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ GH1 Hk2 (in_gzfp_self addr dblocks iblocks g)) as GH2.
  rewrite gz_head_size in GH2. unfold GZ_STATE_SIZE in GH2. specialize (GH2 ltac:(lia) ltac:(lia)).
  assert (ABOVE : forall x : word, bv_unsigned sp + -64 <= bv_unsigned x -> m2 x = m1 x).
  { intros x Hx. eapply Labove; [exact Hfr2| rewrite Hsp'; lia| exact I]. }
  pose proof (pa_rw_cells_eq usegs m1 m2 _ _ FR (fun x Hx => ABOVE x ltac:(cbn [cells_size csize] in Hx; lia))) as FR2.
  pose proof (pa_rw_cells_eq usegs m1 m2 _ _ HC1 (fun x Hx => ABOVE x ltac:(cbn [cells_size csize] in Hx; lia)))
    as HC2.
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite Hsp' in STK2.
  replace (bv_unsigned sp - 64) with (bv_unsigned sp + -64) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (Hmem2 : gz_mem usegs addr dblocks iblocks m2 g inp outp ni).
  { eapply gzm_keeps; [exact Hfields0| eapply ua_gzm_o; [exact Hfields0| exact Hmem| exact Eain| exact MU1| exact WM1|
                                                         exact HWo]| exact Eain| exact Hk2]. }
  assert (Hz2 : gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m2 (addr (g_self g) + GZ_OFF_STRM) g ti to).
  { eapply gzz_keeps; [exact zrd_keeps| exact zri_keeps| | exact Hk2].
    eapply ua_gzz_o; [exact Hz| exact MU1| exact WM1| | exact HWo].
    unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. unfold GZ_STATE_SIZE in TP3, HAlo. cbn [disjoint_from].
    split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
  eapply evt_mono.
  { eapply gld_after_read0 with (A := addr (g_self g)) (lo := lo) (eof := eof) (err := g_err g)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
      (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (msg := msg_addr addr g)
      (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR2 | exact STK2 | exact GH2 | exact MI2 | lia]. }
  intros ms3 H3.
  destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                  -> & MU3 & WM3 & MI3 & STK3 & GH3).
  (* next_out / avail_out: in the state block, past the head; none of the three steps writes them *)
  assert (CELLS1 : rw_cells usegs m1 (addr (g_self g) + GZ_OFF_STRM + 24) [C8 (wz no0); C4 (wz ao0)]).
  { eapply rw_cells_transport; [exact Hcells0| exact MU1| exact WM1|].
    change (Z.of_nat (cells_size [C8 (wz no0); C4 (wz ao0)])) with 12. cbn [disjoint_from].
    unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE in *.
    repeat (split; [lia|]); try exact I. }
  assert (CELLS2 : rw_cells usegs m2 (addr (g_self g) + GZ_OFF_STRM + 24) [C8 (wz no0); C4 (wz ao0)]).
  { pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ CELLS1 Hk2 (in_gzfp_self addr dblocks iblocks g)) as C2.
    change (Z.of_nat (cells_size [C8 (wz no0); C4 (wz ao0)])) with 12 in C2.
    unfold GZ_STATE_SIZE, GZ_OFF_STRM in C2 |- *. apply C2; lia. }
  assert (CELLS3 : rw_cells usegs m3 (addr (g_self g) + GZ_OFF_STRM + 24) [C8 (wz no0); C4 (wz ao0)]).
  { eapply rw_cells_transport; [exact CELLS2| exact MU3| exact WM3|].
    change (Z.of_nat (cells_size [C8 (wz no0); C4 (wz ao0)])) with 12. cbn [disjoint_from].
    unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE in *.
    repeat (split; [lia|]); try exact I. }
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  assert (KEEP : forall x : word, bv_unsigned sp <= bv_unsigned x < bv_unsigned spo ->
                   outside [(H, H + 4)] (bv_unsigned x) -> m3 x = m x).
  { intros x Hx Ho. rewrite MU3 by (cbn [outside]; split; [unfold GZ_STATE_SIZE in HAlo; lia| exact I]).
    rewrite ABOVE by lia. apply MU1. cbn [outside] in Ho |- *. destruct Ho as [Ho _].
    unfold GZ_STATE_SIZE in HAlo. split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
  assert (HC3 : rw_cells usegs m3 H [C4 (wz 0)]).
  { eapply pa_rw_cells_eq; [exact HC2|]. intros x Hx. apply MU3. cbn [outside]. split; [|exact I].
    cbn [cells_size csize] in Hx. unfold GZ_STATE_SIZE in HAlo. lia. }
  assert (MU3' : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -64))) :: fp_of addr (own (Some g))) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (Lown c s' m2 m3 _ _ tp lo Henv2 MU3' WM3 MI3) as [Henv3 Hfr3].
  assert (STKt : stk usegs m3 (bv_unsigned (wz (bv_unsigned sp + -64))) (bv_unsigned spo)).
  { rewrite Hsp'. apply (stk_merge usegs m3 (bv_unsigned sp - 64) (bv_unsigned sp) (bv_unsigned spo)); [| | lia].
    - destruct (stk_split usegs m3 lo (bv_unsigned sp - 64) (bv_unsigned sp) STK3 ltac:(lia)) as [_ S]. exact S.
    - eapply ua_stk_keep; [exact STKu| exact HC3|]. intros x Hx Ho. apply KEEP; [lia| exact Ho]. }
  pose proof (Lpop c s' m3 _ spo (wz (bv_unsigned sp + -64)) tp lo s m _ Henv3 Henv ltac:(rewrite Hsp'; lia) STKt)
    as Henv4.
  change (own (Some (fst (fst (set_eof 1 (set_again 0 g), @nil Z, 0))))) with (own (Some (set_eof 1 (set_again 0 g)))).
  split; [exact Henv4|].
  pose proof (Lmono c s s' m1 m2 spo (wz (bv_unsigned sp + -64)) [] [] Hfr2 ltac:(rewrite Hsp'; lia) (fun x H => H))
    as Fr2.
  pose proof (Lmono c s' s' m2 m3 spo (wz (bv_unsigned sp + -64)) [] [] Hfr3 ltac:(rewrite Hsp'; lia) (fun x H => H))
    as Fr3.
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Fr1 Fr2) Fr3)|].
  split; [exact KEEP|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [|split; [exact HC3| exact CELLS3]].
  unfold rd_after. split; [|split; [exact (ua_er_eof g Her Hmode)| intros g0 E _; injection E as <-; exact Hrd2]].
  split; [split; [reflexivity|]|].
  - assert (ZP1 : rw_cells usegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
    { eapply rw_cells_transport; [exact Hzs| exact MU1| exact WM1|]. rewrite zs_head_size. cbn [disjoint_from].
      unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE in *.
      split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ ZP1 Hk2 (in_gzfp_self addr dblocks iblocks g)) as ZP2.
    rewrite zs_head_size in ZP2. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in ZP2.
    specialize (ZP2 ltac:(lia) ltac:(lia)).
    assert (ZP3 : rw_cells usegs m3 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
    { eapply rw_cells_transport; [exact ZP2| exact MU3| exact WM3|]. rewrite zs_head_size. cbn [disjoint_from].
      unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I]. }
    rewrite (pad0_ag_14 g pad0 0 L16) in GH3.
    refine (gz_rel_hz usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
              m2 m3 g (set_eof 1 (set_again 0 g)) nxt inp outp start skip ni ni no ti to how 1 past rst ao pad0 pad1 p1 p2
              nxt start skip no how eof past rst ao Hfields0 Hmem2 Hz2 Hdisj Hrng _ WM3 GH3 ZP3
              (ua_fields_eof g inp outp nxt start skip ni no how eof past rst ao Hfields0 Hmode)
              Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    eapply munch_weaken; [|exact MU3]. intros x Hx. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx.
    cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia| exact I].
  - intros g0 E. injection E as <-. split; [exact (ua_ok_eof g Hgok0)| split; assumption].
Qed.

Theorem gz_load_ok_u :
  gz_load_stmt_u gops gfuel load_stack addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof using READ zri_keeps zrd_keeps zri_frame zrd_frame law_below law_img LAWS client Halign Hls Hrs read_stack gunr_munr gbind_mbind gret_mret law_errno_cell law_errno law_errno_ptr.
  unfold gz_load_stmt_u. intros g file Bf len H j Hlen.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo spo Henv Hlive E1 E2 E3 HW HB63 HC HHal HH1 HH2 Hlo Hsp Hfc.
  pose proof Hlive as ([[[Hfile Hrel] _] _] & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & _).
  pose proof (pa_zs_outP _ _ _ _ _ _ _ _ _ _ Hzs) as Hc.
  eapply implM_mono.
  { exact (ua_load_okC no ao g file Bf len H j Hlen ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo spo Henv Hlive E1 E2 E3 HW HB63 HC HHal HH1 HH2 Hlo Hsp Hfc
             Hc). }
  intros r s' ms' Hp.
  destruct Hp as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & q17 &
                  P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & _).
  exists q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17.
  repeat (split; [eassumption|]). exact P9.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_avail                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma ua_rw_cells_suffix : forall (m : mem) A cs1 cs2, rw_cells usegs m A (cs1 ++ cs2) ->
  rw_cells usegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof using.
  intros m A cs1 cs2 [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [_ B2].
  rewrite (cells_bytes_length cs1 W1) in B2.
  rewrite cells_size_app in Hw. destruct Hw as (HA & HN & HW).
  split; [split; [exact W2| exact B2]|]. split; [lia|]. split; [lia|].
  intros i Hi. replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia.
  apply HW. lia.
Qed.

(** The two words survive a write confined to gz_avail's 32-byte frame. *)
Lemma ua_cells_stack : forall (m m' : mem) A lo (sp : word) no ao,
  rw_cells usegs m (A + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)] -> A + GZ_STATE_SIZE <= lo ->
  lo <= bv_unsigned sp - 32 -> munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' ->
  rw_cells usegs m' (A + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)].
Proof using.
  intros m m' A lo sp no ao H HA Hl MU. eapply (GzCall.rw_cells_agree usegs m m' _ _ H). intros x Hx. apply MU.
  cbn [outside]. split; [|exact I]. change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12 in Hx.
  unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia.
Qed.

Lemma ua_avail_okD :
  gz_avail_stmtD usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.
Proof using READ zri_keeps zrd_keeps zri_frame zrd_frame law_below law_img LAWS client Halign Hsa Hls Hrs load_stack read_stack gunr_munr gbind_mbind gret_mret law_errno_cell law_errno law_errno_ptr.
  unfold gz_avail_stmtD, gz_contract, call_contract. intros g file no0 ao0 Hsz.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & Hcells0).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (Her g eq_refl Hmode) as (Ehow & Edir & Eain & Heof & Hhave & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as HAal.
  pose proof Hgok as Hgok0.
  destruct Hgok as (_ & _ & _ & _ & Hfdr & Hszr & Hwr & _ & _ & _ & Heofr & _ & _ & _ & _ & _ & _ & Herrr & _).
  unfold in_int in *.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as Hfields0.
  destruct Hfields as (Hfin & Hfout & Hfnxt & Hfrd & Hfrst & Hfskip & Hfni & Hfcomp).
  destruct (Hfrd Hmode) as (Est & Ehw & Eef & Eps).
  rewrite Eain in Hzs.
  assert (Hinp : 0 <= inp < 2 ^ 63) by (eapply pa_inp; [exact Hfields0| exact Hsz| exact Hrng]).
  assert (Hsp96 : lo <= bv_unsigned sp - 96) by lia.
  change (wz (gzio_pc_u FGz_avail)) with (wz GZ_AVAIL).
  unfold Z_OK, Z_BUF_ERROR, Z_MEM_ERROR, Z_DATA_ERROR in Herr.
  (* a return after gz_avail's own frame only *)
  assert (RET : forall m' r, munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono usegs m m' ->
                  mem_inv usegs m' -> (r = 0 \/ r = -1) ->
                  env c s m' (own (Some g)) sp tp lo /\ frame c s s m m' sp [] /\ rres (addr (g_self g)) (g, r) s m' (wz r)).
  { intros m' r MU WM MI' Hr.
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [lia| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr].
    split; [exact Henv'|]. split; [exact Hfr|].
    unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
    split; [exact Hr|]. split; [exact Hmode|].
    split; [|split; assumption].
    eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hf0| exact Eain| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  assert (Hcase : (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) \/ (g_err g <> Z_OK /\ g_err g <> Z_BUF_ERROR))
    by (unfold Z_OK, Z_BUF_ERROR; lia).
  destruct Hcase as [Eob | [N1 N2]].
  2: {
    (* a fatal error: -1 *)
    apply pa_model_fatal; [exact gret_mret| exact N1| exact N2|]. unfold Z_OK, Z_BUF_ERROR in N1, N2.
    eapply evt_mono.
    { eapply gau_fatal with (A := addr (g_self g)) (lo := lo) (eof := eof) (err := g_err g)
        (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
        (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
        (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
        (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (msg := msg_addr addr g)
        (pad0 := pad0_14 g pad0) (pad1 := pad1);
        first [exact Hhead | exact STK | exact MI | exact HAal | (try unfold Z_OK); (try unfold Z_BUF_ERROR); lia]. }
    intros ms' Hret. unfold gau_ret in Hret.
    destruct Hret as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                      -> & MU & WM & MI' & STK' & GH').
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    destruct (RET m' (-1) MU WM MI' (or_intror eq_refl)) as (He' & Hfr' & Hres').
    split; [exact He'|]. split; [exact Hfr'|]. split; [apply keeps_nil|].
    split; [|split; [apply pa_keep_refl; intros E; discriminate E|]].
    2: { exact (ua_cells_stack m m' (addr (g_self g)) lo sp no0 ao0 Hcells0 HAlo ltac:(lia) MU). }
    unfold rd_pos. split; [exact Hres'|]. split; [exact (same_pos_refl g)|].
    unfold look_res. cbn [fst snd]. split; [intros E; discriminate E| intros _; unfold Z_OK, Z_BUF_ERROR; lia]. }
  destruct Heof as [E0|E1].
  2: {
    (* at end of file already: 0 *)
    apply pa_model_eof; [exact gret_mret| exact Eob| lia|].
    eapply evt_mono.
    { eapply gau_eof with (A := addr (g_self g)) (lo := lo) (eof := eof) (err := g_err g)
        (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
        (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
        (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
        (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (msg := msg_addr addr g)
        (pad0 := pad0_14 g pad0) (pad1 := pad1);
        first [exact Hhead | exact STK | exact MI | exact HAal | exact Eob | lia]. }
    intros ms' Hret. unfold gau_ret in Hret.
    destruct Hret as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                      -> & MU & WM & MI' & STK' & GH').
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    destruct (RET m' 0 MU WM MI' (or_introl eq_refl)) as (He' & Hfr' & Hres').
    split; [exact He'|]. split; [exact Hfr'|]. split; [apply keeps_nil|].
    split; [|split; [apply pa_keep_refl; intros _; lia|]].
    2: { exact (ua_cells_stack m m' (addr (g_self g)) lo sp no0 ao0 Hcells0 HAlo ltac:(lia) MU). }
    unfold rd_pos. split; [exact Hres'|]. split; [exact (same_pos_refl g)|].
    unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz| intros E; discriminate E]. }
  (* the load: gz_load(state, in, size, &got) *)
  assert (Eeof0 : eof = 0) by lia. clear Eef. subst eof.
  apply ua_model_avail; [exact Eob| exact E0| exact Eain|].
  eapply implM_evt.
  { eapply gau_to_load with (A := addr (g_self g)) (lo := lo) (err := g_err g)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
      (direct := g_direct g) (how := how) (start := start) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (msg := msg_addr addr g)
      (pad0 := pad0_14 g pad0) (pad1 := pad1) (ni := ni) (ti := ti) (no := no) (ao := ao) (to := to) (zp1 := p1) (zp2 := p2);
      first [exact Hhead | exact Hzs | exact STK | exact MI | exact HAal | exact Eob | lia]. }
  intros ms1 Hat. unfold gau_at_load in Hat.
  destruct Hat as (u0 & u1 & u2 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & j &
                   -> & FR & STK1 & GH1 & ZP1 & MU1 & WM1 & MI1).
  (* gz_avail's 16 low frame bytes: 12, then [got] at sp + 12 *)
  pose proof (rw_cells_split_CB usegs m1 (bv_unsigned sp + -32) [] 16 j [C8 s0; C8 ra] [12%nat; 4%nat] FR eq_refl)
    as FRs.
  cbn [app mk_CB_cells] in FRs.
  pose proof (rw_cells_prefix usegs m1 _ [CB 12 (firstn 12 j)] _ FRs) as FRa.
  pose proof (ua_rw_cells_suffix m1 _ [CB 12 (firstn 12 j)] _ FRs) as FRbc.
  cbn [cells_size csize Nat.add] in FRbc.
  pose proof (rw_cells_prefix usegs m1 _ [CB 4 (firstn 4 (skipn 12 j))] _ FRbc) as FRb.
  pose proof (ua_rw_cells_suffix m1 _ [CB 4 (firstn 4 (skipn 12 j))] _ FRbc) as FRc.
  cbn [cells_size csize Nat.add] in FRc.
  replace (bv_unsigned sp + -32 + Z.of_nat 12) with (bv_unsigned sp + -20) in FRb, FRc by lia.
  replace (bv_unsigned sp + -20 + Z.of_nat 4) with (bv_unsigned sp + -16) in FRc by lia.
  assert (Hsp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit by lia; lia).
  assert (HW1 : Forall (fun iv => disjoint_from [(bv_unsigned sp - 32, bv_unsigned sp)] (fst iv) (snd iv - fst iv))
                       (gz_fp addr dblocks iblocks g)).
  { eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  assert (MU1o : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lown c s m m1 _ sp tp lo Henv MU1o WM1 MI1) as [Henv1 Hfr1].
  assert (Hgf1 : gzh s m1 (addr (g_self g)) (Some g)).
  { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hf0| exact Eain| exact MU1| exact WM1| exact HW1]. }
  assert (Hmem1 : gz_mem usegs addr dblocks iblocks m1 g inp outp ni).
  { eapply gzm_away; [exact Hfields0| exact Hmem| exact Eain| exact MU1| exact WM1| exact HW1]. }
  (* gz_load's buffer, in: writable, size bytes (gz_ok's in length in read mode) *)
  assert (HWin : wr_at usegs m1 inp (g_size g)).
  { destruct Hmem1 as (Hin1 & _). destruct (Hin1 Hsz) as [_ Hw].
    pose proof Hgok0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinlen & _).
    specialize (Hinlen Hsz). rewrite Hmode, Z.eqb_refl in Hinlen.
    unfold gz_bytes in Hw. rewrite length_map in Hw. unfold zlen in Hinlen. rewrite Hinlen in Hw.
    replace (1 * g_size g) with (g_size g) in Hw by lia. exact Hw. }
  pose proof (ua_cells_stack m m1 (addr (g_self g)) lo sp no0 ao0 Hcells0 HAlo ltac:(lia) MU1) as CELLS1.
  pose proof (ua_load_okC no0 ao0 g (addr (g_self g)) inp (g_size g) (bv_unsigned sp + -20) (firstn 4 (skipn 12 j))
                ltac:(lia)) as LD.
  eapply implM_mono.
  { eapply (LD (wz PC_GAU_LOAD_RET) (wz (bv_unsigned sp + -32)) gp tp u0 u1 u2 (wz (addr (g_self g))) s1
              (wz (addr (g_self g))) (wz inp) (wz (g_size g)) (wz (bv_unsigned sp + -20)) b4 b5 b6 b7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F fc m1 c s lo sp);
      [exact Henv1| | reflexivity| reflexivity| reflexivity| exact HWin| lia| exact FRb| apply ua_sp20_mod; exact Hsp|
       rewrite Hsp'; lia| lia| rewrite Hsp'; lia| rewrite Hsp'; apply ua_sp32_mod; exact Hsp| exact Hfc| exact CELLS1].
    unfold rd_live, at_file. split; [split; [exact Hgf1| reflexivity]|]. split; [exact Hmode|].
    split; [exact Her| exact Hrok]. }
  intros r s' ms2 Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & KEEP & Er & Ec0 & Haft & HC2 & CELLS2).
  subst r c0. split; [reflexivity|]. cbn [fst] in Henv2.
  change (own (Some (set_eof 1 (set_again 0 g)))) with (own (Some g)) in Henv2.
  rewrite ret_pc_even by (unfold PC_GAU_LOAD_RET; lia).
  (* gz_avail's frame: kept but [got], which holds 0 *)
  assert (FRa2 : rw_cells usegs m2 (bv_unsigned sp + -32) [CB 12 (firstn 12 j)]).
  { eapply pa_rw_cells_eq; [exact FRa|]. intros x Hx. cbn [cells_size csize] in Hx. apply KEEP; [rewrite Hsp'; lia|].
    cbn [outside]. split; [lia| exact I]. }
  assert (FRc2 : rw_cells usegs m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
  { eapply pa_rw_cells_eq; [exact FRc|]. intros x Hx. cbn [cells_size csize] in Hx. apply KEEP; [rewrite Hsp'; lia|].
    cbn [outside]. split; [lia| exact I]. }
  assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -32) [CB 12 (firstn 12 j); C4 (wz 0); C8 s0; C8 ra]).
  { change [CB 12 (firstn 12 j); C4 (wz 0); C8 s0; C8 ra] with ([CB 12 (firstn 12 j)] ++ ([C4 (wz 0)] ++ [C8 s0; C8 ra])).
    apply rw_cells_app_intro; [exact FRa2|]. cbn [cells_size csize Nat.add].
    replace (bv_unsigned sp + -32 + Z.of_nat 12) with (bv_unsigned sp + -20) by lia.
    apply rw_cells_app_intro; [exact HC2|]. cbn [cells_size csize Nat.add].
    replace (bv_unsigned sp + -20 + Z.of_nat 4) with (bv_unsigned sp + -16) by lia. exact FRc2. }
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2.
  destruct (stk_split usegs m2 lo (bv_unsigned sp - 32) (bv_unsigned sp) STK2 ltac:(lia)) as [STK2' _].
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2' by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  (* the handle after gz_load: set_eof 1 g, its cells afresh *)
  destruct Haft as ([[Hfile2 Hrel2] Hok2] & Her2 & Hrok2).
  destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 &
                     q0 & q1 & r1 & r2 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
  pose proof Hfields2 as Hfields2'.
  destruct Hfields2' as (_ & _ & _ & Hfrd2 & _).
  destruct (Hfrd2 Hmode) as (_ & _ & Eef2 & _).
  change (g_eof (set_eof 1 (set_again 0 g))) with 1 in Eef2. subst eof2.
  change (s_ain (g_strm (set_eof 1 (set_again 0 g)))) with (s_ain (g_strm g)) in Hzs2. rewrite Eain in Hzs2.
  assert (Hinp2 : 0 <= inp2 < 2 ^ 63) by (eapply pa_inp; [exact Hfields2| exact Hsz| exact Hrng2]).
  (* gz_avail after gz_load: next_in = in, avail_in = 0, return 0 *)
  eapply evt_mono.
  { eapply gau_after_load0 with (A := addr (g_self g)) (lo := lo) (err := g_err g) (j := firstn 12 j)
      (have := x_have (g_x g)) (nxt := nxt2) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp2) (outp := outp2)
      (direct := g_direct g) (how := how2) (start := start2) (past := past2) (level := g_level g)
      (strategy := g_strategy g) (reset := rst2) (skip := skip2) (seek := g_seek g) (msg := msg_addr addr g)
      (pad0 := pad0_14 (set_eof 1 (set_again 0 g)) q0) (pad1 := q1) (ni := ni2) (ti := ti2) (no := no2) (ao := ao2) (to := to2) (zp1 := r1) (zp2 := r2);
      first [exact FR2 | exact STK2' | exact Hhead2 | exact Hzs2 | exact MI2 | lia]. }
  intros ms3 H3.
  destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                  -> & MU3 & WM3 & MI3 & STK3 & GH3 & ZP3).
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  (* env: the stores are the handle's own *)
  assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (Lown c s' m2 m3 _ sp tp lo Henv2 MU3' WM3 MI3) as [Henv3 Hfr3].
  change (own (Some (fst (pa_after g, 0)))) with (own (Some g)).
  split; [exact Henv3|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 Hfr2) Hfr3)|].
  split; [apply keeps_nil|].
  split; [|split; [exact (pa_after_keep g)|]].
  2: { (* next_out / avail_out: gz_load kept the pre's two words; the relation's after gz_load are those *)
       pose proof (pa_zs_outP _ _ _ _ _ _ _ _ _ _ ZP3) as Zm'.
       pose proof (pa_zs_outP _ _ _ _ _ _ _ _ _ _ Hzs2) as Zm.
       assert (Eb : cells_bytes [C8 (wz no2); C4 (wz ao2)] = cells_bytes [C8 (wz no0); C4 (wz ao0)]).
       { destruct Zm as [[_ B1] _]. destruct CELLS2 as [[_ B2] _].
         apply (pa_bytes_uniqueP m2 _ _ _ B1 B2). rewrite !cells_bytes_length by (cbn; tauto). reflexivity. }
       exact (pa_cells_eqP m3 _ _ [C8 (wz no0); C4 (wz ao0)] Zm' ltac:(cbn; tauto) Eb eq_refl). }
  (* the result: 0, the handle [pa_after g] *)
  unfold rd_pos. split; [|split; [exact (same_pos_refl g)|]].
  2: { unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz| intros E; discriminate E]. }
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [left; reflexivity|]. split; [exact Hmode|].
  split; [|split; [exact (pa_er_after g Her Hmode)| intros g0 E _; injection E as <-; exact (Hrok2 _ eq_refl Hmode)]].
  split; [split; [reflexivity|]|].
  - refine (gz_rel_hz usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
              m2 m3 (set_eof 1 (set_again 0 g)) (pa_after g) nxt2 inp2 outp2 start2 skip2 ni2 inp2 no2 ti2 to2 how2 1 past2 rst2 ao2
              q0 q1 r1 r2 nxt2 start2 skip2 no2 how2 1 past2 rst2 ao2 Hfields2 Hmem2 Hz2 Hdisj2 Hrng2 _ WM3 GH3 ZP3
              (pa_fields_after addr (set_eof 1 (set_again 0 g)) inp2 outp2 nxt2 start2 skip2 ni2 inp2 no2 how2 1 past2 rst2 ao2 Hfields2
                 Hmode)
              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    eapply munch_weaken; [|exact MU3]. intros x Hx. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx.
    cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia| exact I].
  - intros g0 E. injection E as <-. split; [exact (pa_ok_after g Hgok0)| split; assumption].
Qed.

(** [gz_avail_stmt] from the d-form: the relation's stream head gives the two words. *)
Theorem gz_avail_ok_u :
  gz_avail_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.
Proof using READ zri_keeps zrd_keeps zri_frame zrd_frame law_below law_img LAWS client Halign Hsa Hls Hrs load_stack read_stack gunr_munr gbind_mbind gret_mret law_errno_cell law_errno law_errno_ptr.
  unfold gz_avail_stmt, gz_contract, call_contract. intros g file Hsz.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  pose proof Hpre as ([[[Hfile Hrel] _] _] & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & _).
  pose proof (pa_zs_outP _ _ _ _ _ _ _ _ _ _ Hzs) as Hc.
  assert (Hc' : rw_cells usegs m (file + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)]) by exact Hc.
  eapply implM_mono.
  { exact (ua_avail_okD g file no ao Hsz ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6 F fc m c s lo Henv (conj Hpre Hc') Hlo Hsp Hfc). }
  intros r s' ms' Hp. unfold gz_post in Hp |- *.
  destruct Hp as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & q17 &
                  E1 & E2 & E3 & E4 & E5 & R1 & _).
  exists q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17.
  repeat (split; [eassumption|]). exact R1.
Qed.

Theorem gz_avail_okD_u :
  gz_avail_stmtD usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.
Proof using READ zri_keeps zrd_keeps zri_frame zrd_frame law_below law_img LAWS client Halign Hsa Hls Hrs load_stack read_stack gunr_munr gbind_mbind gret_mret law_errno_cell law_errno law_errno_ptr.
  exact ua_avail_okD.
Qed.

End Avail.

(** * GzR.PReadGC — gz_read's direct COPY arm at zlib 1.4, plain image (             S3 /       , 2026-11-12)

    [copy_arm_ok : PReadGK.copy_arm_stmt], the interface S6 froze in GzR/PReadGK (stage preadg-copy-if-s1): from the
    copy loop's head with [out] empty, not at the end, how COPY and a large request, the machine runs 1.4's inlined
    gz_load into the caller's buffer and reaches the progress update [RReadGS.PC_GRP] with gz_load's result.

    The walk, over the segments of GzR/RReadGS (proved in GzR/RReadG):
    - [grmg_to_copy]: [again] := 0 and errno := 0 (its cell at tp - 164), to the read loop's head.  [again] is 0 on a
      read handle already ([er_rd]'s last clause), so the model's handle [set_again 0 g] is [g] and the head's bytes
      are the model's; the relation is rebuilt by [PFetchGR.pfr_rel] from what the two stores keep ([ca_entry]);
    - the loop ([ca_loop], induction on the fuel, invariant [cinv]: [pr_inv] for [g] and the caller's buffer holding
      [acc ++ got] and then the unwritten rest): [grc_read], read's contract with the slice as the client's write
      ([pr_call_ret_buf]), then [grc_more] (the head again), [grc_full] (the progress update, flag 0), [grc_eof]
      ([eof] := 1 by [pr_rel_hd] / [pr_inv_head], flag 0), or the failed read;
    - the failed read ([ca_err_arm]): no read on a handle's fd answers EAGAIN ([read_spec]'s last conjunct), so
      [grc_err] goes to strerror(errno), [grc_err_strerr] to gz_error(state, Z_ERRNO, text), [grc_err_flag] to the
      progress update with flag -1.  x.have is 0 in this arm, so the machine's head is the model's and gz_error's
      handle is [PFetchGM.gerro g 0 e mg (out's bytes)] ([PFetchGR.gerro_rel], S2's pieces).
    No Axiom, no Admitted. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzKeep GzHead14 GzErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame RLook RDecomp14 RFetch RRead PAvail PFetch
  GzReadCalls GzReadContractsG GzReadCallsG RAvail RAvailG RReadGS RReadG PAvailGL PAvailG GzReadContractsGN
  GzReadContractsGNr PFetchGM PFetchGR PFetchGS PReadGK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzComp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* Small facts                                                               *)
(* ------------------------------------------------------------------------- *)

Lemma ca_set_again_same : forall {ptr DS IS : Type} (g : gzst ptr DS IS), g_again g = 0 -> set_again 0 g = g.
Proof. intros ptr DS IS g H. destruct g. cbn in H. subst. reflexivity. Qed.

(** gz_error's handle on [g] with x.have 0, in [PFetchGM.gerro]'s form ([out] holding its own bytes). *)
Lemma ca_gerro_eq : forall {ptr DS IS : Type} (g : gzst ptr DS IS) e mg,
  set_msg mg (set_err e (set_have 0 g)) = gerro g 0 e mg (b_data (g_out g)).
Proof.
  intros ptr DS IS g e mg. unfold gerro.
  destruct g as [self [xh xn xp] mode fd path size want inb [op od] direct junk how again start eof past level strategy
                 reset skip seek err msg strm].
  reflexivity.
Qed.

Lemma ca_gz_bytes_un : forall l : list byte, gz_bytes (map bv_unsigned l) = l.
Proof.
  intros l. unfold gz_bytes. induction l as [|b l IH]; cbn [map]; [reflexivity|].
  rewrite IH. f_equal. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

(** read put [bs] at the front of the [get] bytes at [E] (the first [get] of [rest]): the bytes read, then what is
    left unwritten. *)
Lemma ca_buf_step : forall (m' : mem) E (rest : list byte) get (bs : list Z),
  0 <= get <= Z.of_nat (length rest) -> zlen bs <= get ->
  u8arr psegs m' E (gz_bytes (lput (map bv_unsigned (firstn (Z.to_nat get) rest)) 0 bs)) ->
  u8arr psegs m' (E + get) (skipn (Z.to_nat get) rest) ->
  exists rest', Z.of_nat (length rest') = Z.of_nat (length rest) - zlen bs
    /\ u8arr psegs m' E (gz_bytes bs) /\ u8arr psegs m' (E + zlen bs) rest'.
Proof.
  intros m' E rest get bs Hg Hb U1 U2.
  set (w := map bv_unsigned (firstn (Z.to_nat get) rest)) in *.
  assert (Lw : length w = Z.to_nat get) by (unfold w; rewrite length_map, length_firstn; lia).
  unfold lput in U1. change (Z.to_nat 0) with 0%nat in U1. rewrite firstn_O in U1. cbn [app Nat.add] in U1.
  unfold gz_bytes in U1. rewrite map_app in U1. apply (proj1 (GzComp.u8arr_app _ _ _ _)) in U1.
  destruct U1 as [Ua Ub]. rewrite length_map in Ub.
  exists (map (Z_to_bv 8) (skipn (length bs) w) ++ skipn (Z.to_nat get) rest).
  split; [|split].
  - rewrite length_app, length_map, !length_skipn, Lw. unfold zlen in *. lia.
  - exact Ua.
  - apply pr_u8arr_app; [exact Ub|].
    rewrite length_map, length_skipn, Lw.
    replace (E + zlen bs + Z.of_nat (Z.to_nat get - length bs)) with (E + get) by (unfold zlen in *; lia).
    exact U2.
Qed.

(* ------------------------------------------------------------------------- *)
(* The arm                                                                   *)
(* ------------------------------------------------------------------------- *)

Section CopyArm.
Context {St ptr DS IS Cl : Type} {X : @RCtx St ptr DS IS Cl} {R : @RRun St ptr DS IS Cl X}.
Local Notation G := (gzst ptr DS IS).
Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation grel := (gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation ra := r_ra. Local Notation sp := r_sp. Local Notation gp := r_gp. Local Notation tp := r_tp.
Local Notation s0 := r_s0. Local Notation s1 := r_s1. Local Notation s2 := r_s2. Local Notation s3 := r_s3.
Local Notation s4 := r_s4. Local Notation s5 := r_s5. Local Notation s6 := r_s6. Local Notation s7 := r_s7.
Local Notation s8 := r_s8. Local Notation s9 := r_s9. Local Notation s10 := r_s10. Local Notation s11 := r_s11.
Local Notation c := r_c. Local Notation lo := r_lo. Local Notation sE := r_sE. Local Notation mE := r_mE.
Local Notation g0 := r_g0. Local Notation A := r_A. Local Notation Bf := r_Bf. Local Notation len0 := r_len0.
Local Notation spf := (wz (bv_unsigned sp + -112)).
Local Notation P := (bv_unsigned tp + -164).

(** A pure callee ([gret] of its result): its contract is a run to its post. *)
Lemma ca_call_ret : forall {X0} (a : X0) s Q ms, implM psegs (gret gops a) s Q ms -> evt psegs (Q a s) ms.
Proof. intros X0 a s Q ms H. rewrite gret_mret in H. unfold implM, mret in H. exact H. Qed.

(** The ranges the walk reads a read handle's words in (S6's PFetchG.pfg_rd_rng, restated). *)
Lemma ca_rd_rng : forall g : G, er_rd g -> g_mode g = GZ_READ -> gz_ok g ->
  0 <= s_ain (g_strm g) < 2 ^ 30 /\ 0 <= g_size g < 2 ^ 30 /\ (g_eof g = 0 \/ g_eof g = 1)
  /\ 0 <= x_have (g_x g) < 2 ^ 31 /\ - 2 ^ 31 <= g_how g < 2 ^ 31 /\ 0 <= g_fd g < 2 ^ 31.
Proof.
  intros g Her Hm Hok. destruct (Her Hm) as (E1 & _ & _ & _ & E5 & _ & E7 & _ & E9 & E10 & E11 & _).
  destruct Hok as (H1 & _ & _ & _ & H5 & H6 & _ & _ & H9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & H19 & _).
  unfold in_int in *.
  assert (Hs : 0 <= g_size g < 2 ^ 30) by (destruct E9 as [E|E]; lia).
  split; [|split; [exact Hs| split; [exact E5| split; [exact H1| split; lia]]]].
  destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [Z0|Z0]; [lia|]. destruct (E7 Z0) as (off & _ & H0 & Hle). lia.
Qed.

(** What a COPY handle inside the invariant gives the walk. *)
Lemma ca_facts : forall st m (g : G), pr_inv st m g -> g_how g = COPY ->
  g_mode g = GZ_READ /\ gz_erG (Some g) /\ g_again g = 0 /\ 0 < g_size g < 2 ^ 30 /\ 0 <= g_fd g < 2 ^ 31
  /\ (g_eof g = 0 \/ g_eof g = 1) /\ 0 <= s_ain (g_strm g) < 2 ^ 30 /\ rd_file st (g_fd g)
  /\ Forall (fun b => 0 <= b < 256) (b_data (g_out g)) /\ msg_ok g.
Proof.
  intros st m g Hinv Hhow.
  pose proof Hinv as (_ & _ & _ & Hgf & HerG & Hm & Hrok & _).
  destruct Hgf as [_ Hok]. destruct (Hok g eq_refl) as (Hgok & _ & _).
  pose proof (HerG g eq_refl) as Her.
  destruct (ca_rd_rng g Her Hm Hgok) as (Hain & Hsz0 & Heof & _ & _ & Hfd).
  destruct (Her Hm) as (_ & _ & _ & _ & _ & E6 & _ & _ & _ & _ & _ & _ & _ & _ & Hmok & Hout & _ & _ & _ & Eag).
  assert (Hszn : g_size g <> 0).
  { intros E. destruct (E6 E) as [_ EL]. rewrite Hhow in EL. unfold COPY, LOOK in EL. lia. }
  split; [exact Hm|]. split; [exact HerG|]. split; [exact Eag|]. split; [lia|]. split; [exact Hfd|].
  split; [exact Heof|]. split; [exact Hain|]. split; [exact (Hrok g eq_refl Hm)|]. split; [exact Hout| exact Hmok].
Qed.

(** The owned blocks miss the state block. *)
Lemma ca_own_self : forall (g : G) iv, A = addr (g_self g) -> ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  In iv (fp_of addr (gz_owned dblocks iblocks g)) -> A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A.
Proof.
  intros g iv Hfile HD Hiv. unfold gz_fp, gz_allocs, fp_of in HD. cbn [map ivs_disjoint fst snd] in HD.
  destruct HD as [HD _]. rewrite Forall_forall in HD. rewrite Hfile. apply HD. exact Hiv.
Qed.

Section Arm.
Variables (g : G) (acc : list Z).
Variable K : G * list Z * Z -> St -> machine_state -> Prop.
Hypothesis Hh0 : x_have (g_x g) = 0.
Hypothesis Hhow : g_how g = COPY.
Hypothesis Hacc : zlen acc < len0.
Hypothesis HK : forall (g1 : G) (got : list Z) (r : Z) (st1 : St) (m1 : mem) (rest1 : list byte)
          (ra1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x26 x27 t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc1 : bv 32),
     pr_inv st1 m1 g1 -> frm0 fc1 -> (r = 0 \/ r = -1) -> zlen got <= len0 - zlen acc ->
     u8arr psegs m1 Bf (gz_bytes (acc ++ got)) -> Z.of_nat (length rest1) = len0 - zlen acc - zlen got ->
     u8arr psegs m1 (Bf + zlen acc + zlen got) rest1 ->
     x_have (g_x g1) = 0 -> same_posG g g1 ->
     K (g1, got, r) st1
       (MS (mkR ra1 spf gp tp t0 t1 t2 (wz A) (wz (len0 - zlen acc)) (wz r)
                a1 a2 a3 a4 a5 a6 a7 (wz (Bf + zlen acc)) (wz (zlen acc)) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                (wz (zlen got)) x26 x27 t3 t4 t5 t6)
           F1 (wz PC_GRP) fc1 None m1 (seg_rom psegs)).

Local Notation len := (len0 - zlen acc).
Local Notation buf := (Bf + zlen acc).

(** gz_load's loop: the invariant for [g] (reads leave the handle alone), the caller's buffer holding [acc ++ got]
    and then the unwritten rest. *)
Definition cinv (got : list Z) (s : St) (m : mem) : Prop :=
  pr_inv s m g /\ u8arr psegs m Bf (gz_bytes (acc ++ got))
  /\ exists rest, Z.of_nat (length rest) = len - zlen got /\ u8arr psegs m (buf + zlen got) rest.

(** The caller's buffer across writes inside the state block. *)
Lemma ca_buf_away : forall s m m' (g' : G) (l : list byte) a, pr_inv s m g' ->
  munch [(A, A + 136)] m m' -> wmono psegs m m' ->
  Bf <= a -> a + Z.of_nat (length l) <= Bf + len0 -> u8arr psegs m a l -> u8arr psegs m' a l.
Proof.
  intros s m m' g' l a Hinv MU WM H1 H2 U. pose proof (pr_sepA s m g' Hinv) as DA.
  eapply u8arr_transport; [exact U| exact MU| exact WM|]. cbn [disjoint_from]. split; [|exact I].
  unfold GZ_STATE_SIZE in DA. lia.
Qed.

(** The failed read: errno [e] (not EAGAIN) is read back through its cell, strerror(e), gz_error(state, Z_ERRNO,
    text), then the progress update with flag -1 and the bytes read so far. *)
Lemma ca_err_arm : forall (got : list Z) (s' : St) (m2 : mem) (e : Z) (rest : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  0 < e < 4096 -> e <> 11 -> 0 <= zlen got < len ->
  pr_inv s' m2 g -> errno_at s' m2 e ->
  u8arr psegs m2 Bf (gz_bytes (acc ++ got)) -> Z.of_nat (length rest) = len - zlen got ->
  u8arr psegs m2 (buf + zlen got) rest -> frm0 fc ->
  implM psegs (gbind gops (gz_error gops g Z_ERRNO (Some (gstrerror gops e))) (fun g' => gret gops (g', got, -1))) s' K
    (MS (mkR (wz PC_GRC_RET) spf gp tp t0 t1 t2 (wz A) (wz len) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz (zlen acc)) (wz P) (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz (zlen got)) (wz len) (wz len)
             t3 t4 t5 t6) F (wz PC_GRC_RET) fc None m2 (seg_rom psegs)).
Proof.
  laws. rhyps.
  intros got s' m2 e rest t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc He Hne Hgot Hinv2 Herrno U2 Hrl Ur2 Hfc.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  destruct (ca_facts s' m2 g Hinv2 Hhow) as (Hm & HerG & Eag & Hsz & Hfd & Heof & Hain & Hrd2 & Hout & Hmok).
  assert (Hszn : g_size g <> 0) by lia.
  pose proof Hinv2 as (Henv2 & _ & FR2 & Hgf2 & _).
  destruct (pr_stk s' m2 g Hinv2) as [STK2 MI2].
  destruct (pr_rel s' m2 g Hinv2) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & q0 & q1 & r1 & r2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Hsrc & Esk & L16).
  (* errno's cell holds [e], apart from the state block *)
  pose proof (law_errno_at _ _ _ _ _ _ _ _ Henv2 Herrno) as EC.
  destruct (law_errno_cell _ _ _ _ _ _ _ Henv2) as (_ & Htp1 & Htp2 & Htp3).
  assert (HselfP : P + 4 <= A \/ A + GZ_STATE_SIZE <= P).
  { rewrite Forall_forall in Htp3. pose proof (Htp3 _ (in_gzfp_self addr dblocks iblocks g)) as D.
    cbn [fst snd] in D. rewrite <- Hfile in D. lia. }
  (* the head as the segment reads it: [again] = 0 *)
  assert (E2 : pad0_ag 0 (pad0_14 g q0) = pad0_14 g q0)
    by (rewrite (pad0_ag_14 g q0 0 L16), (ca_set_again_same g Eag); reflexivity).
  assert (L12 : (12 <= length (pad0_14 g q0))%nat) by (rewrite (pad0_14_len g q0 L16); lia).
  pose proof Hhead as GHe. rewrite <- E2 in GHe.
  eapply implM_evt.
  { eapply (grc_err_ok A lo); first [exact HA0 | exact HAlo | exact Hlo0 | exact GHe | exact L12 | exact EC
                                    | exact HselfP | exact MI2 | (left; exact Hne) | lia]. }
  intros ms3 (b1 & m3 & -> & GH3 & MU3 & WM3 & MI3).
  rewrite (proj2 (Z.eqb_neq e 11) Hne) in GH3. change (if false then 1 else 0) with 0 in GH3. rewrite E2 in GH3.
  (* the head store wrote the bytes that were there: the invariant at [m3] *)
  assert (MU3' : munch [(A, A + 184)] m2 m3) by (apply (pr_munch_A m2 m3 A (A + 136)); [lia| lia| exact MU3]).
  assert (FR3 : grd_frame m3 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  { destruct FR2 as [j FR2]. exists j. eapply rw_cells_transport; [exact FR2| exact MU3| exact WM3|].
    cbn [disjoint_from cells_size csize Nat.add]. split; [|exact I]. unfold GZ_STATE_SIZE in HAlo. lia. }
  assert (Hgf3 : gzh s' m3 A (Some g)).
  { refine (pr_rel_hd s' m2 m3 g g A nxt nxt inp outp (g_start g) skip skip ni no no ti to (g_how g) (g_eof g) (g_eof g)
              (g_past g) (g_past g) rst ao ao q0 q1 r1 r2 Hfile Hgok HA0 HA63 Hfields Hmem Hz Hdisj Hrng Hsrc MU3' WM3
              GH3 _ Hfields eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
              eq_refl).
    eapply rw_cells_transport; [exact Hzs| exact MU3| exact WM3|].
    cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
  pose proof Hinv2 as (_ & _ & _ & _ & _ & _ & Hrok2 & _).
  pose proof (pr_inv_head s' m2 m3 g g Hinv2 MU3' WM3 MI3 FR3 Hgf3 HerG Hm Hrok2 eq_refl) as Hinv3.
  assert (U3 : u8arr psegs m3 Bf (gz_bytes (acc ++ got))).
  { eapply ca_buf_away; [exact Hinv2| exact MU3| exact WM3| | | exact U2].
    - lia.
    - unfold gz_bytes. rewrite length_map, length_app. unfold zlen in *. lia. }
  assert (Ur3 : u8arr psegs m3 (buf + zlen got) rest)
    by (eapply ca_buf_away; [exact Hinv2| exact MU3| exact WM3| lia| lia| exact Ur2]).
  (* strerror(e) *)
  pose proof Hinv3 as (Henv3 & _).
  set (Kall := fp_of addr (own (Some g))).
  change (wz GAV_STRERROR) with (wz GZC_STRERROR).
  pose proof (STRERR (own (Some g)) Kall e He) as SE. unfold call_contract in SE.
  eapply implM_evt.
  { eapply ca_call_ret. eapply SE; [exact Henv3| reflexivity| rewrite pr_sp'; lia| exact pr_sp_mod| exact Hfc]. }
  intros ms6 Hp6. unfold gz_post in Hp6.
  destruct Hp6 as (u0 & u1 & u2 & c0' & c1' & c2' & c3' & c4' & c5' & c6' & c7' & u3 & u4 & u5 & u6 & F6 & fc6 & m6 & -> &
                   Hfc6 & Henv6 & Hfr6 & Hk6 & (M & -> & HMc & HMro & HMl & HMs)).
  rewrite ret_pc_even by (unfold PC_GRC_STRERR_RET; lia).
  assert (Hgf6 : gzh s' m6 A (Some g)).
  { eapply gzf_keeps; [exact zrd_keeps| exact zri_keeps| exact Hgf3| exact Hsrc| exact Hk6]. }
  destruct (pr_call_ret s' s' m3 m6 g g Hinv3 Hfr6 Henv6 Hgf6 HerG Hm Hrok2) as [Hinv6 Hag6].
  assert (U6 : u8arr psegs m6 Bf (gz_bytes (acc ++ got))).
  { eapply (GzCall.u8arr_agree psegs); [exact U3|]. intros x Hx. apply Hag6.
    unfold gz_bytes in Hx. rewrite length_map, length_app in Hx. unfold zlen in *. lia. }
  assert (Ur6 : u8arr psegs m6 (buf + zlen got) rest)
    by (eapply (GzCall.u8arr_agree psegs); [exact Ur3|]; intros x Hx; apply Hag6; lia).
  destruct (pr_stk s' m6 g Hinv6) as [STK6 MI6].
  eapply implM_evt; [eapply (grc_err_strerr_ok A lo); first [exact HA0 | exact HAlo | exact Hlo0]|].
  intros ms7 ->.
  (* gz_error(state, Z_ERRNO, text) *)
  destruct (pr_rel s' m6 g Hinv6) as (nxt6 & inp6 & outp6 & skip6 & ni6 & no6 & ti6 & to6 & rst6 & ao6 & p0 & p1 & z1 & z2 &
    Hhead6 & Hzs6 & Hfields6 & Hmem6 & Hz6 & Hdisj6 & Hrng6 & _ & _ & _ & Hsrc6 & _ & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ & Hpc
                      & Hplen & _).
  assert (Hpath6 : cstr psegs m6 (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem6 as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng6 (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (own_err dblocks iblocks g)).
  { unfold own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (own_err_sep addr dblocks iblocks g Hszn Hdisj6) as HOdisj.
  pose proof (own_err_perm dblocks iblocks g Hszn) as HOperm.
  pose proof (GZERR g Z_ERRNO (Some (gstrerror gops e)) M (own_err dblocks iblocks g) nxt6 inp6 outp6 (g_start g) skip6
                (g_how g) (g_eof g) (g_past g) rst6 p0 p1 ltac:(unfold in_int, Z_ERRNO; lia) Hinterr
                ltac:(rewrite <- Hfile; exact HA0) ltac:(rewrite <- Hfile; exact HA63)
                Hplen Hpin HOdisj Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GAV_GZERROR) with (wz (gzio_pc FGz_error)).
  pose proof Hinv6 as (Henv6i & _).
  assert (Henv6' : env c s' m6 ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ own_err dblocks iblocks g) spf tp lo).
  { eapply Lperm; [exact HOperm| exact Henv6i]. }
  apply pr_implM_gbind'.
  eapply implM_mono.
  { eapply GE; [exact Henv6' | | rewrite pr_sp'; lia | exact pr_sp_mod | exact Hfc6].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite <- Hfile. exact Hhead6.
    - exact Hpath6.
    - rewrite <- Hfile. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact HMc|]. split; [exact HMro|]. split; [exact HMl|]. split; [reflexivity|].
      intros _. exact HMs. }
  intros g2 st8 ms8 Hp8. unfold gz_post in Hp8.
  destruct Hp8 as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F8 & fc8 & m8 & -> &
                   Hfc8 & Henv8 & Hfr8 & Hk8 & (Her8 & Hmok8 & Hhead8 & Hmsg8)).
  rewrite ret_pc_even by (unfold PC_GRC_GZERR_RET; lia).
  destruct Her8 as (h' & e' & mg & Eg' & He' & Hh').
  assert (Eh' : h' = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Hh0]).
  subst h'. rewrite (ca_gerro_eq g e' mg) in Eg'. subst g2.
  set (dout := b_data (g_out g)) in *.
  set (g8 := gerro g 0 e' mg dout) in *.
  (* the handle gz_error left, inside the invariant *)
  pose proof Hfields6 as (_ & Hfo & _).
  assert (Hol : out_live g) by (split; [exact Hszn| left; exact Hm]).
  destruct (Hfo Hol) as (po & Epo & Eoutp).
  assert (Hout_e : In (po, zlen dout) (own_err dblocks iblocks g)).
  { unfold own_err, buf_allocs. rewrite Epo. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
  assert (Hout_o : In (outp6, outp6 + zlen dout) (fp_of addr (own_err dblocks iblocks g))).
  { rewrite Eoutp. exact (in_fp addr _ (po, zlen dout) Hout_e). }
  assert (KTail : forall pn, In pn (buf_allocs (g_in g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                                    :: z_allocs dblocks iblocks g) -> In pn (own_err dblocks iblocks g)).
  { intros pn Hpn. unfold own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
    apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  assert (KPe : keeps psegs (kept_erro addr dblocks iblocks g) m6 m8).
  { eapply keeps_sub; [exact Hk8|]. apply not_outside_sub. unfold kept_erro. constructor.
    - exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      apply KTail. exact Hpn. }
  assert (U8o : u8arr psegs m8 outp6 (gz_bytes dout)).
  { pose proof Hmem6 as (_ & Hmo & _).
    apply (GzCall.u8arr_agree psegs m6 m8 _ _ (Hmo Hol)).
    eapply keeps_agree_iv; [exact Hk8| right; exact Hout_o| lia| unfold gz_bytes, zlen, dout; rewrite length_map; lia]. }
  assert (ZP8 : rw_cells psegs m8 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni6 (s_ain (g_strm g)) ti6 no6 ao6 to6 z1 z2)).
  { rewrite <- Hfile.
    eapply pa_keeps_cells; [exact Hzs6| exact Hk8| left; reflexivity| rewrite <- Hfile; lia|].
    rewrite zs_head_size. rewrite <- Hfile. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. lia. }
  assert (Hrel8 : grel m8 (addr (g_self g)) g8).
  { unfold g8.
    eapply gerro_rel;
      first [exact zrd_keeps | exact zri_keeps | exact zrd_frame | exact zri_frame | exact Hfields6 | exact Hmem6
             | (rewrite <- Hfile; exact Hz6) | exact Hdisj6 | exact Hrng6 | exact ZP8 | exact Hm | exact Hszn
             | exact Hsrc6 | exact KPe | exact U8o | reflexivity | idtac].
    - exact Hhead8.
    - intros p bs Em. exact (Hmsg8 p bs Em). }
  assert (Hgf8 : gzh st8 m8 A (Some g8)).
  { split; [split; [exact Hfile| rewrite Hfile; exact Hrel8]|].
    intros g1 E. injection E as <-. split; [| split; [exact HA0| exact HA63]].
    unfold g8. apply gerro_ok; [exact Hgok| exact He'| reflexivity]. }
  assert (HerG8 : gz_erG (Some g8)).
  { intros g1 E. injection E as <-. unfold g8.
    apply gerro_er; [exact (HerG g eq_refl)| exact Hm| exact He'| exact Hmok8| exact Hout]. }
  assert (Hrok8 : rd_okG rd_file (Some g8) st8).
  { intros g1 E Hm1. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr8 Hrd2). }
  assert (Henv8' : env c st8 m8 (own (Some g8)) spf tp lo).
  { eapply Lperm; [exact (gerro_perm dblocks iblocks g 0 e' mg dout Hszn eq_refl)| exact Henv8]. }
  destruct (pr_call_ret s' st8 m6 m8 g g8 Hinv6 Hfr8 Henv8' Hgf8 HerG8 Hm Hrok8) as [Hinv8 Hag8].
  assert (U8 : u8arr psegs m8 Bf (gz_bytes (acc ++ got))).
  { eapply (GzCall.u8arr_agree psegs); [exact U6|]. intros x Hx. apply Hag8.
    unfold gz_bytes in Hx. rewrite length_map, length_app in Hx. unfold zlen in *. lia. }
  assert (Ur8 : u8arr psegs m8 (buf + zlen got) rest)
    by (eapply (GzCall.u8arr_agree psegs); [exact Ur6|]; intros x Hx; apply Hag8; lia).
  (* the flag, at the progress update *)
  apply pr_implM_gret.
  eapply evt_cut; [eapply (grc_err_flag_ok A lo); first [exact HA0 | exact HAlo | exact Hlo0]|].
  intros ms9 ->. apply evt_done.
  eapply HK; [exact Hinv8| exact Hfc8| right; reflexivity| lia| exact U8| exact Hrl| exact Ur8| reflexivity|].
  split; [reflexivity| split; [reflexivity| split; reflexivity]].
Qed.

(** gz_load's loop from its head, [got] read so far ([h] its count, in s9). *)
Lemma ca_loop : forall (k : nat) (got : list Z) (h : Z) (s : St) (m : mem)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  h = zlen got -> cinv got s m -> 0 <= zlen got < len -> frm0 fc ->
  implM psegs (gz_load_loop gops k g len got) s K
    (MS (mkR ra' spf gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz (zlen acc)) (wz P)
             (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len) t3 t4 t5 t6)
        F (wz PC_GRC_LOOP) fc None m (seg_rom psegs)).
Proof.
  laws. rhyps.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  induction k as [|k IH]; intros got h s m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Eh INV Hgot Hfc.
  { cbn [gz_load_loop]. apply pr_implM_gunr. }
  subst h.
  destruct INV as (Hinv & U & (rest & Hrl & Ur)).
  destruct (ca_facts s m g Hinv Hhow) as (Hm & HerG & Eag & Hsz & Hfd & Heof & Hain & Hrd & Hout & Hmok).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & _ & _ & Hrok & Hcl).
  destruct (pr_stk s m g Hinv) as [STK MI].
  pose proof (pr_sep s m g Hinv) as Hsep.
  destruct (pr_rel s m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & q0 & q1 & r1 & r2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Hsrc & Esk & L16).
  set (get := Z.min (len - zlen got) GZ_MAXPUT).
  assert (Hget : 0 < get <= len - zlen got /\ get <= 2 ^ 30) by (subst get; unfold GZ_MAXPUT; lia).
  (* the machine to read's entry *)
  eapply implM_evt.
  { eapply (grc_read_ok A lo); first [exact HA0 | exact HAlo | exact Hlo0 | exact Hhead | lia]. }
  intros ms1 (t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
  cbn [gz_load_loop]. change (Z.min (len - zlen got) GZ_MAXPUT) with get.
  apply pr_implM_gbind'. unfold c_read. apply pr_implM_gbind'.
  set (E := buf + zlen got).
  assert (EE : E = Bf + zlen acc + zlen got) by reflexivity.
  set (w := map bv_unsigned (firstn (Z.to_nat get) rest)).
  assert (Hwl : zlen w = get) by (unfold w, zlen; rewrite length_map, length_firstn; lia).
  set (Kx := fp_of addr (own (Some g))).
  assert (Hdst : dst_ok addr (own (Some g)) [(E, E + zlen w)] E (zlen w)) by (right; reflexivity).
  assert (Hdisj' : disj_all [(E, E + zlen w)] Kx).
  { unfold disj_all, Kx. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g).
    eapply Forall_impl; [|exact Hsep]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  assert (Hw31 : zlen w < 2 ^ 31) by lia.
  assert (Hc1 : Bf <= E) by lia.
  assert (Hc2 : 0 <= zlen w) by lia.
  assert (Hc3 : E + zlen w <= Bf + len0) by lia.
  assert (Hc4 : 0 <= get <= Z.of_nat (length rest)) by lia.
  pose proof (READ (own (Some g)) [(E, E + zlen w)] Kx (g_fd g) E w Hfd Hw31 Hdst Hdisj') as RD.
  unfold call_contract in RD.
  replace (gsys_read gops (g_fd g) get) with (gsys_read gops (g_fd g) (zlen w)) by (rewrite Hwl; reflexivity).
  assert (Usl : u8arr psegs m E (gz_bytes w) /\ u8arr psegs m (E + get) (skipn (Z.to_nat get) rest)).
  { unfold w. rewrite ca_gz_bytes_un.
    pose proof Ur as Ur0. rewrite <- (firstn_skipn (Z.to_nat get) rest) in Ur0.
    apply (proj1 (GzComp.u8arr_app _ _ _ _)) in Ur0. destruct Ur0 as [U1 U2].
    rewrite length_firstn in U2.
    replace (buf + zlen got + Z.of_nat (Nat.min (Z.to_nat get) (length rest))) with (E + get) in U2 by lia.
    split; [exact U1| exact U2]. }
  eapply implM_mono.
  { change (wz GI_READ) with (wz GZC_READ). eapply RD; [exact Henv | | | | exact Hfc].
    - cbv beta. split; [exact Hrd|]. split; [exact (proj1 Usl)|]. split; [reflexivity|]. split; [reflexivity|].
      split; [rewrite Hwl; reflexivity|]. split.
      + unfold kx_off, Kx. apply Forall_forall. intros iv Hiv. left. constructor; [|constructor].
        exists (fst iv), (snd iv). split; [destruct iv; exact Hiv| lia].
      + right. apply (CLSUB c s spf Bf len0 E (zlen w)); [| lia| lia| lia].
        apply (CLSP c s sp spf Bf len0 Hcl). rewrite pr_sp'. lia.
    - rewrite pr_sp'. lia.
    - exact pr_sp_mod. }
  intros [r bs] s' ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Ec0 & Hrd2 & Hrr & Hpos & Hneg).
  cbn [fst snd] in *. subst c0.
  rewrite ret_pc_even by (unfold PC_GRC_RET; lia).
  (* the invariant after the call: read wrote the slice alone *)
  assert (Hgf2 : gzh s' m2 A (Some g)).
  { eapply gzf_keeps; [exact zrd_keeps| exact zri_keeps| exact Hgf| exact Hsrc| exact Hk2]. }
  assert (Hrok2 : rd_okG rd_file (Some g) s').
  { intros g1 E1 Hm1. injection E1 as <-. exact Hrd2. }
  destruct (pr_call_ret_buf s s' m m2 g g E (zlen w) Hinv Hfr2 Henv2 Hgf2 HerG Hm Hrok2 Hc1 Hc2 Hc3) as [Hinv2 Hag2].
  assert (Hpre2 : u8arr psegs m2 Bf (gz_bytes (acc ++ got))).
  { eapply (GzCall.u8arr_agree psegs); [exact U|]. intros x Hx.
    unfold gz_bytes in Hx. rewrite length_map, length_app in Hx. apply Hag2; unfold zlen in *; lia. }
  assert (Utl2 : u8arr psegs m2 (E + get) (skipn (Z.to_nat get) rest)).
  { eapply (GzCall.u8arr_agree psegs); [exact (proj2 Usl)|]. intros x Hx. rewrite length_skipn in Hx.
    apply Hag2; lia. }
  destruct (Z_lt_le_dec r 0) as [Rneg | Rnn].
  { (* read failed *)
    destruct (Hneg Rneg) as (Herrno & Uw & Hnag).
    assert (Ef : (r <? 0) = true) by (apply Z.ltb_lt; exact Rneg). rewrite Ef in *.
    rewrite pa_gzw_wz in *.
    replace (sys_failed r) with true
      by (unfold sys_failed; symmetry; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    apply pr_implM_gret. apply evt_done. cbv beta iota zeta.
    assert (Hne11 : - r <> 11) by (clear -Hnag; unfold EAGAIN in Hnag; lia).
    unfold blocked, EAGAIN.
    replace (- r =? 11) with false by (symmetry; apply Z.eqb_neq; exact Hne11).
    cbn [andb]. cbv iota.
    (* the slice is as it was *)
    assert (Ur2 : u8arr psegs m2 (buf + zlen got) rest).
    { rewrite <- (firstn_skipn (Z.to_nat get) rest). apply pr_u8arr_app.
      - unfold w in Uw. rewrite ca_gz_bytes_un in Uw. exact Uw.
      - rewrite length_firstn.
        replace (buf + zlen got + Z.of_nat (Nat.min (Z.to_nat get) (length rest))) with (E + get) by lia.
        exact Utl2. }
    apply (ca_err_arm got s' m2 (- r) rest); first [exact Hinv2 | exact Herrno | exact Hpre2 | exact Hrl | exact Ur2
                                                  | exact Hfc2 | exact Hne11 | lia]. }
  destruct (Hpos Rnn) as (Erl & Erw & Umid & Hbr).
  assert (Ef : (r <? 0) = false) by (apply Z.ltb_ge; exact Rnn). rewrite Ef in *.
  rewrite pa_gzw_wz in *.
  replace (sys_failed r) with false by (unfold sys_failed; symmetry; apply andb_false_intro2; apply Z.ltb_ge; lia).
  apply pr_implM_gret. apply evt_done. cbv beta iota.
  assert (Hzb : zlen bs = r) by (symmetry; exact Erl).
  (* the buffer after the read: the bytes read, then what is left unwritten *)
  assert (Hc5 : zlen bs <= get) by lia.
  destruct (ca_buf_step m2 E rest get bs Hc4 Hc5 Umid Utl2) as (rest' & Hrl' & Ubs & Ur').
  assert (U2 : u8arr psegs m2 Bf (gz_bytes (acc ++ got ++ bs))).
  { rewrite app_assoc. unfold gz_bytes. rewrite map_app. apply pr_u8arr_app; [exact Hpre2|].
    rewrite length_map, length_app.
    replace (Bf + Z.of_nat (length acc + length got)) with E by (unfold zlen in *; lia).
    exact Ubs. }
  destruct (Z.eq_dec r 0) as [R0 | RP].
  - (* end of file: [eof] := 1 *)
    assert (Ebs : bs = [])
      by (destruct bs as [|b0 bs']; [reflexivity| exfalso; unfold zlen in Hzb; cbn [length] in Hzb; lia]).
    rewrite R0 in *. clear R0. subst bs.
    rewrite app_nil_r in U2. change (zlen (@nil Z)) with 0 in *. rewrite Z.add_0_r in Ur'.
    cbv iota. apply pr_implM_gret.
    destruct (pr_stk s' m2 g Hinv2) as [STK2 MI2].
    destruct (pr_rel s' m2 g Hinv2) as (nxt2 & inp2 & outp2 & skip2 & ni2 & no2 & ti2 & to2 & rst2 & ao2 & p0 & p1 & z1 & z2 &
      Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2 & Hfile2 & Hgok2 & HA632 & Hsrc2 & _ & _).
    eapply evt_cut.
    { eapply (grc_eof_ok A lo); first [exact HA0 | exact HAlo | exact Hlo0 | exact Hhead2 | exact MI2 | lia]. }
    intros ms3 (b1 & m3 & -> & GH3 & MU3 & WM3 & MI3).
    assert (MU3' : munch [(A, A + 184)] m2 m3) by (apply (pr_munch_A m2 m3 A (A + 136)); [lia| lia| exact MU3]).
    pose proof Hinv2 as (_ & _ & FR2 & _).
    assert (FR3 : grd_frame m3 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
    { destruct FR2 as [j FR2]. exists j. eapply rw_cells_transport; [exact FR2| exact MU3| exact WM3|].
      cbn [disjoint_from cells_size csize Nat.add]. split; [|exact I]. unfold GZ_STATE_SIZE in HAlo. lia. }
    assert (Hgf3 : gzh s' m3 A (Some (set_eof 1 g))).
    { refine (pr_rel_hd s' m2 m3 g (set_eof 1 g) A nxt2 nxt2 inp2 outp2 (g_start g) skip2 skip2 ni2 no2 no2 ti2 to2
                (g_how g) (g_eof g) 1 (g_past g) (g_past g) rst2 ao2 ao2 p0 p1 z1 z2 Hfile2 (pr_eof_ok g Hgok2) HA0 HA632
                Hfields2 Hmem2 Hz2 Hdisj2 Hrng2 Hsrc2 MU3' WM3 GH3 _
                (pr_eof_fields addr g inp2 outp2 nxt2 (g_start g) skip2 ni2 no2 (g_how g) (g_eof g) (g_past g) rst2 ao2
                   Hfields2 Hm)
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      eapply rw_cells_transport; [exact Hzs2| exact MU3| exact WM3|].
      cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia. }
    pose proof (pr_inv_head s' m2 m3 g (set_eof 1 g) Hinv2 MU3' WM3 MI3 FR3 Hgf3 (pr_eof_er g HerG) Hm
                  (pr_rd_same g (set_eof 1 g) s' Hrok2 eq_refl eq_refl) eq_refl) as Hinv3.
    assert (U3 : u8arr psegs m3 Bf (gz_bytes (acc ++ got))).
    { eapply ca_buf_away; [exact Hinv2| exact MU3| exact WM3| | | exact U2].
      - lia.
      - unfold gz_bytes. rewrite length_map, length_app. unfold zlen in *. lia. }
    assert (Ur3 : u8arr psegs m3 E rest')
      by (eapply ca_buf_away; [exact Hinv2| exact MU3| exact WM3| lia| lia| exact Ur']).
    apply evt_done.
    eapply (HK (set_eof 1 g) got 0 s' m3 rest');
      [exact Hinv3| exact Hfc2| left; reflexivity| lia| exact U3| lia| exact Ur3| exact Hh0|].
    split; [reflexivity| split; [reflexivity| split; reflexivity]].
  - (* bytes came in *)
    assert (Rp : 0 < r) by lia.
    assert (Ezl : zlen (got ++ bs) = zlen got + r) by (rewrite pr_zlen_app, Hzb; reflexivity).
    assert (Ur2 : u8arr psegs m2 (buf + zlen (got ++ bs)) rest').
    { rewrite Ezl. replace (buf + (zlen got + r)) with (E + zlen bs) by lia. exact Ur'. }
    destruct r as [|p|p]; [lia | | lia].
    cbv beta iota zeta.
    rewrite (firstn_all2 bs) by (unfold zlen in Hzb; lia).
    destruct (zlen (got ++ bs) <? len) eqn:Elt.
    + (* more to read: the loop again *)
      apply Z.ltb_lt in Elt.
      eapply implM_evt.
      { eapply (grc_more_ok A lo); first [exact HA0 | exact HAlo | exact Hlo0 | lia]. }
      intros ms3 (b1 & ->).
      apply (IH (got ++ bs) (zlen got + Z.pos p) s' m2); [exact (eq_sym Ezl)| | lia| exact Hfc2].
      split; [exact Hinv2|]. split; [exact U2|]. exists rest'. split; [lia| exact Ur2].
    + (* the last chunk: the progress update, flag 0 *)
      apply Z.ltb_ge in Elt. apply pr_implM_gret.
      eapply evt_cut.
      { eapply (grc_full_ok A lo); first [exact HA0 | exact HAlo | exact Hlo0 | lia]. }
      intros ms3 (b1 & ->).
      apply evt_done. rewrite <- Ezl.
      eapply (HK g (got ++ bs) 0 s' m2 rest');
        [exact Hinv2| exact Hfc2| left; reflexivity| lia| exact U2| lia| exact Ur2| exact Hh0|].
      split; [reflexivity| split; [reflexivity| split; reflexivity]].
Qed.

End Arm.

(** THE ARM: from the copy loop's head ([again] := 0, errno := 0), then gz_load's loop. *)
Theorem copy_arm_ok0 : copy_arm_spec.
Proof.
  unfold copy_arm_spec.
  intros g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 F fc K
         Hinv Hh0 Hne Hhow Hbig Hacc Hb Hrl Hu Hposm Hfc HK.
  laws. rhyps.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  destruct (ca_facts st m g Hinv Hhow) as (Hm & HerG & Eag & Hsz & Hfd & Heof & Hain & Hrd & Hout & Hmok).
  assert (Hszn : g_size g <> 0) by lia.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & _ & _ & Hrok & Hcl).
  destruct (pr_stk st m g Hinv) as [STK MI].
  destruct (pr_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & q0 & q1 & r1 & r2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Hsrc & Esk & L16).
  (* errno's cell *)
  destruct (law_errno_cell _ _ _ _ _ _ _ Henv) as ([ev EC0] & Htp1 & Htp2 & Htp3).
  assert (HselfP : bv_unsigned tp + -160 <= A \/ A + GZ_STATE_SIZE <= bv_unsigned tp + -164).
  { pose proof Htp3 as T. rewrite Forall_forall in T. pose proof (T _ (in_gzfp_self addr dblocks iblocks g)) as D.
    cbn [fst snd] in D. rewrite <- Hfile in D. exact D. }
  pose proof Hhead as GH0. rewrite Hh0 in GH0.
  unfold gz_load. rewrite (ca_set_again_same g Eag).
  eapply implM_evt.
  { eapply (grmg_to_copy_ok A lo); first [exact HA0 | exact HAlo | exact Hlo0 | exact GH0 | exact Hzs | exact Hne
                                         | exact Hhow | exact EC0 | exact MI | exact HselfP | lia]. }
  intros ms1 (ra1 & b0 & b1 & m1 & -> & GH1 & EC1 & MU1 & WM1 & MI1).
  (* the head holds the bytes it held: [again] was 0 *)
  rewrite (pad0_ag_14 g q0 0 L16), (ca_set_again_same g Eag) in GH1.
  (* env and the frame across the two stores (the state block's head and errno's cell) *)
  assert (MUe : munch ((lo, bv_unsigned spf) :: (bv_unsigned tp + -164, bv_unsigned tp + -160)
                        :: fp_of addr (own (Some g))) m m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & Hx2 & Hx3).
    split; [|split; [exact Hx2| exact I]].
    change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx3.
    pose proof (outside_in _ _ _ _ Hx3 (in_gzfp_self addr dblocks iblocks g)) as Hn. rewrite <- Hfile in Hn.
    unfold GZ_STATE_SIZE in Hn. lia. }
  assert (Hsp1 : bv_unsigned spf <= bv_unsigned sp) by (rewrite pr_sp'; lia).
  assert (Hsp2 : lo <= bv_unsigned spf <= bv_unsigned spf) by (rewrite pr_sp'; lia).
  destruct (law_errno c st m m1 (own (Some g)) spf spf tp lo Henv Hsp2 MUe WM1 MI1
              (ex_intro (fun e : word => rw_cells psegs m1 P [C4 e]) (wz 0) EC1)) as [Henv1 Hfr1].
  assert (Fr0 : frame c st st m m1 sp []).
  { exact (Lmono c st st m m1 sp spf [] [] Hfr1 Hsp1 (fun x H => H)). }
  assert (Hag1 : forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m1 x = m x).
  { intros x Hx. exact (client_keep c st st m m1 sp [] Bf len0 x Fr0 Hcl Hx I). }
  assert (FR1 : grd_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  { destruct FR as [j FR]. exists j. eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|].
    cbn [disjoint_from cells_size csize Nat.add]. unfold GZ_STATE_SIZE in HAlo.
    split; [lia| split; [lia| exact I]]. }
  (* the relation at [m1], from what the two stores keep *)
  assert (KP : keeps psegs (kr_of addr dblocks iblocks g) m m1).
  { eapply munch_keeps; [exact MU1| exact WM1|]. intros x Hx.
    destruct (not_outside_in _ _ Hx) as (l & u & Hin & Hlu).
    cbn [outside].
    assert (Hcase : (A + 136 <= l /\ u <= A + GZ_STATE_SIZE)
                    \/ In (l, u) (fp_of addr (gz_owned dblocks iblocks g))).
    { unfold kr_of in Hin. destruct Hin as [E|Hin].
      - left. injection E as <- <-. rewrite <- Hfile. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
      - right. exact (kr_of_owned addr dblocks iblocks g (l, u) Hszn Hin). }
    destruct Hcase as [[H1 H2]|Hown].
    - unfold GZ_STATE_SIZE in *. split; [lia| split; [lia| exact I]].
    - pose proof (ca_own_self g (l, u) Hfile Hdisj Hown) as D1.
      pose proof Htp3 as T. rewrite Forall_forall in T.
      pose proof (T _ (in_gzfp_owned addr dblocks iblocks g _ Hown)) as D2. cbn [fst snd] in D1, D2.
      unfold GZ_STATE_SIZE in D1. split; [lia| split; [lia| exact I]]. }
  assert (Hol : out_live g) by (split; [exact Hszn| left; exact Hm]).
  assert (Hrel1 : grel m1 (addr (g_self g)) g).
  { eapply pfr_rel with (g := g) (m := m) (pad0 := q0) (pad1 := q1) (p1 := r1) (p2 := r2);
      [exact zrd_keeps| exact zri_keeps| exact Hfields| exact Hmem| rewrite <- Hfile; exact Hz| exact Hdisj| exact Hrng
      | exact Hsrc| exact KP| | | | exact Hfields| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
      | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
    - (* [out] is an owned block: apart from the state block and from errno's cell *)
      intros _. pose proof Hmem as (_ & Hmo & _). pose proof Hfields as (_ & Hfo & _).
      destruct (Hfo Hol) as (po & Epo & Eoutp).
      assert (Hown : In (outp, outp + zlen (b_data (g_out g))) (fp_of addr (gz_owned dblocks iblocks g))).
      { rewrite Eoutp. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact Hszn| exact Epo]. }
      pose proof (ca_own_self g _ Hfile Hdisj Hown) as D1.
      pose proof Htp3 as T. rewrite Forall_forall in T.
      pose proof (T _ (in_gzfp_owned addr dblocks iblocks g _ Hown)) as D2. cbn [fst snd] in D1, D2.
      eapply u8arr_transport; [exact (Hmo Hol)| exact MU1| exact WM1|].
      cbn [disjoint_from]. unfold gz_bytes. rewrite length_map. unfold GZ_STATE_SIZE in D1. unfold zlen in *.
      split; [lia| split; [lia| exact I]].
    - rewrite <- Hfile. unfold head_cells. rewrite Hh0. exact GH1.
    - rewrite <- Hfile. eapply rw_cells_transport; [exact Hzs| exact MU1| exact WM1|].
      cbn [disjoint_from]. rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB in *.
      split; [lia| split; [lia| exact I]]. }
  assert (Hgf1 : gzh st m1 A (Some g)).
  { split; [split; [exact Hfile| rewrite Hfile; exact Hrel1]|].
    intros g1 E. injection E as <-. exact (conj Hgok (conj HA0 HA63)). }
  assert (Hinv1 : pr_inv st m1 g).
  { refine (conj Henv1 (conj _ (conj FR1 (conj Hgf1 (conj HerG (conj Hm (conj Hrok Hcl))))))).
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m1 sp spf [] [(Bf, Bf + len0)] Hfr1 Hsp1 (fun x _ => I))). }
  (* the caller's buffer is the client's: untouched *)
  assert (Hb1 : u8arr psegs m1 Bf (gz_bytes acc)).
  { eapply (GzCall.u8arr_agree psegs); [exact Hb|]. intros x Hx. apply Hag1.
    unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  assert (Hu1 : u8arr psegs m1 (Bf + zlen acc) rest).
  { eapply (GzCall.u8arr_agree psegs); [exact Hu|]. intros x Hx. apply Hag1. lia. }
  eapply ca_loop with (g := g) (acc := acc) (k := gfuel) (got := @nil Z) (h := 0);
    first [exact Hh0 | exact Hhow | exact Hacc | exact HK | exact Hfc | reflexivity
          | (change (zlen (@nil Z)) with 0; lia) | idtac].
  split; [exact Hinv1|]. split; [rewrite app_nil_r; exact Hb1|].
  exists rest. change (zlen (@nil Z)) with 0. rewrite Z.sub_0_r, Z.add_0_r. split; [exact Hrl| exact Hu1].
Qed.

End CopyArm.

Theorem copy_arm_ok : copy_arm_stmt.
Proof. intros St ptr DS IS Cl X R. exact (@copy_arm_ok0 St ptr DS IS Cl X R). Qed.

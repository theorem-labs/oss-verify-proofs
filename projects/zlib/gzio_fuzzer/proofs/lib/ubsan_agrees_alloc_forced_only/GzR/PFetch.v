(* SPDX-License-Identifier: MIT *)
(** * GzR.PFetch — gz_fetch's and gzdirect's contracts on the empty file

    [GzReadContracts.gz_fetch_stmt] and [gzdirect_stmt] on gzio's plain 1.4 image, from [GzR.RFetch]'s segments,
    gz_look's contract ([gz_look_stmt], [GzR.PLook]) and gz_decomp's ([PDecomp.gz_decomp_stmt]).
    gz_fetch (1.4): a serious error without a stall returns -1 at once; else the loop. A plain read handle is at LOOK
    or GZIP. At LOOK it looks: -1 is passed on, a handle still at LOOK returns 0, and a 'G' handle (now GZIP) goes to
    the loop test, where x.have is 0 and so eof decides: at eof (avail_in is 0) it returns 0, else it decompresses.
    At GZIP it sets next_out / avail_out and decompresses: -1 is passed on, and a 0 comes at eof with nothing
    produced, so the loop test returns 0.
    gzdirect (1.4): a fresh read handle looks first, then gz_skip_have (a no-op with nothing produced); the result is
    direct == 1. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzReadCalls GzRFrame RLook RDecomp14 RFetch
  PAvail PDecomp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** A function's frame back to stack. *)
Lemma pf_frame_stk : forall m lo sp n cs,
  stk psegs m lo (sp + - n) -> rw_cells psegs m (sp + - n) cs -> Z.of_nat (cells_size cs) = n -> lo <= sp + - n ->
  stk psegs m (sp - n) sp.
Proof.
  intros m lo sp n cs H1 H2 Hn H3. pose proof (stk_release psegs m lo _ _ H1 H2 H3) as S.
  rewrite Hn in S. replace (sp + - n + n) with sp in S by lia.
  destruct (stk_split psegs m lo (sp - n) sp S ltac:(destruct S as (S0 & S1 & _); lia)) as [_ S2]. exact S2.
Qed.

(* ------------------------------------------------------------------------- *)
(* The handle gz_fetch hands gz_decomp                                       *)
(* ------------------------------------------------------------------------- *)

Section RelF.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.

(** next_out = out, avail_out = size << 1. *)
Definition pf_gz (g : G) : G := set_nout 0 (set_aout (g_size g * 2) g).

(** [gz_fields] for it, with any next_out / avail_out words (a read handle pins them nowhere). *)
Lemma pf_fields_gz : forall (g : G) inp outp nxt start skip ni no how eof past rst ao no' ao',
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (pf_gz g) inp outp nxt start skip ni no' how eof past rst ao'.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao no' ao' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _) Hm.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 _))))))).
  try (apply conj); intros Hc; exfalso; try unfold comp_live in Hc;
    lazymatch type of Hc with _ /\ _ => destruct Hc as (_ & Hc & _) | _ => idtac end;
    change (g_mode g = GZ_WRITE) in Hc; rewrite Hm in Hc; unfold GZ_READ, GZ_WRITE in Hc; lia.
Qed.

Lemma pf_ok_gz : forall g : G, gz_ok g -> g_size g < 2 ^ 30 -> gz_ok (pf_gz g).
Proof.
  intros g (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
            H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26) Hs.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj _ (conj _
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
  - change (0 <= 0 <= 2 * g_size g). lia.
  - change (0 <= g_size g * 2 < 2 ^ 32 /\ (g_mode g <> GZ_READ -> g_size g * 2 <= 2 * g_size g)). lia.
Qed.

(** 1.4's gz_skip_have does nothing when nothing is pending. *)
Lemma pf_skip_have0 : forall g : G, x_have (g_x g) = 0 -> 0 <= g_skip g ->
  g_seek g = (if g_skip g =? 0 then 0 else 1) -> gz_skip_have g = g.
Proof.
  intros g Hh Hs Hk. unfold gz_skip_have. rewrite Hh.
  replace (0 >? g_skip g) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  destruct g as [self [xh xn xp] mode fd path size want inb out direct junk how again start eof past level strategy
                 reset skip seek err msg strm].
  cbn in Hh, Hs, Hk |- *. subst xh. unfold set_skip14. cbn. rewrite Z.sub_0_r, !Z.add_0_r, <- Hk. reflexivity.
Qed.

End RelF.

Section Fetch.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hsf : 48 + stack_of FGz_look <= stack_of FGz_fetch.
Hypothesis Hsfd : 48 + stack_of FGz_decomp <= stack_of FGz_fetch.
Hypothesis Hsf48 : 48 <= stack_of FGz_fetch.
Hypothesis Hsd : 16 + stack_of FGz_look <= stack_of FGzdirect.
Hypothesis Hsd16 : 16 <= stack_of FGzdirect.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x60000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis LOOKC :
  gz_look_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Hypothesis DECOMP :
  gz_decomp_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.

Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rpos := (rd_pos psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Lemma pf_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs x s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pf_implM_gret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

(** One round at LOOK. *)
Lemma pf_model_look : forall n (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_how g = LOOK ->
  implM psegs (gz_look gops gfuel g) s (fun z s' ms' =>
     (snd z = 0 \/ snd z = -1)
     /\ (snd z = -1 -> evt psegs (Q (fst z, -1) s') ms')
     /\ (snd z = 0 -> g_how (fst z) = LOOK -> evt psegs (Q (fst z, 0) s') ms')
     /\ (snd z = 0 -> g_how (fst z) <> LOOK ->
           if (x_have (g_x (fst z)) =? 0) && ((g_eof (fst z) =? 0) || negb (s_ain (g_strm (fst z)) =? 0))
           then implM psegs (gz_fetch_loop gops gfuel n (fst z)) s' Q ms'
           else evt psegs (Q (fst z, 0) s') ms')) ms ->
  implM psegs (gz_fetch_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Ehow H. cbn [gz_fetch_loop]. apply pf_implM_gbind'. rewrite Ehow, Z.eqb_refl. cbv beta iota.
  apply pf_implM_gbind'. eapply implM_mono; [exact H|]. intros [ga ra] s' ms' (Hr & Hm1 & Hl & Hg).
  cbn [fst snd] in Hr, Hm1, Hl, Hg. cbv beta iota.
  destruct Hr as [-> | ->].
  - change (0 =? -1) with false. cbv beta iota.
    destruct (Z.eq_dec (g_how ga) LOOK) as [E|E].
    + rewrite E, Z.eqb_refl. cbv beta iota. apply pf_implM_gret. apply evt_done. cbv beta iota.
      apply pf_implM_gret. exact (Hl eq_refl E).
    + replace (g_how ga =? LOOK) with false by (symmetry; apply Z.eqb_neq; exact E). cbv beta iota.
      apply pf_implM_gret. apply evt_done. cbv beta iota.
      specialize (Hg eq_refl E).
      destruct ((x_have (g_x ga) =? 0) && ((g_eof ga =? 0) || negb (s_ain (g_strm ga) =? 0)));
        [exact Hg| apply pf_implM_gret; exact Hg].
  - change (-1 =? -1) with true. cbv beta iota. apply pf_implM_gret. apply evt_done. cbv beta iota.
    apply pf_implM_gret. exact (Hm1 eq_refl).
Qed.

(** One round at GZIP: next_out / avail_out, gz_decomp; its 0 ends the loop. *)
Lemma pf_model_gzip : forall n (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_how g = GZIP ->
  implM psegs (gz_decomp gops gfuel (pf_gz g) false) s (fun z s' ms' =>
     (snd z = -1 -> evt psegs (Q (fst (fst z), -1) s') ms')
     /\ (snd z <> -1 ->
           (x_have (g_x (fst (fst z))) =? 0) && ((g_eof (fst (fst z)) =? 0) || negb (s_ain (g_strm (fst (fst z))) =? 0))
           = false
           /\ evt psegs (Q (fst (fst z), 0) s') ms')) ms ->
  implM psegs (gz_fetch_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Ehow H. cbn [gz_fetch_loop]. apply pf_implM_gbind'. rewrite Ehow.
  change (GZIP =? LOOK) with false. change (GZIP =? COPY) with false. change (GZIP =? GZIP) with true.
  cbv beta iota zeta.
  apply pf_implM_gbind'. eapply implM_mono; [exact H|]. intros [[gb acc] rb] s' ms' (Hm1 & Hgo).
  cbn [fst snd] in Hm1, Hgo. cbv beta iota.
  destruct (Z.eq_dec rb (-1)) as [->|N].
  - change (-1 =? -1) with true. cbv beta iota. apply pf_implM_gret. apply evt_done. cbv beta iota.
    apply pf_implM_gret. exact (Hm1 eq_refl).
  - replace (rb =? -1) with false by (symmetry; apply Z.eqb_neq; exact N). cbv beta iota.
    apply pf_implM_gret. apply evt_done. cbv beta iota. destruct (Hgo N) as [Et Hev]. rewrite Et. cbv beta iota.
    apply pf_implM_gret. exact Hev.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_fetch                                                                  *)
(* ------------------------------------------------------------------------- *)

Section Run.
Variables (g0 : G) (c : Cl) (sE : St) (mE : mem) (sp tp gp ra : word) (lo : Z).
Variables (s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 : word).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_fetch.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hhv0 : x_have (g_x g0) = 0.

Local Notation usp := (bv_unsigned sp).
Local Notation A := (addr (g_self g0)).
Local Notation FR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -48)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 (wz 2) s3r s4r s5r s6r s7r s8r s9r
       s10 s11 t3 t4 t5 t6).

Local Notation Qf :=
  (gz_post psegs env frame ra sp gp tp s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 c sE mE lo [] []
     (fun r : G * Z => own (Some (fst r))) (rpos g0 A)).

(** Inside gz_fetch's frame, with the handle [g] at [A]. *)
Definition pf_hinv (g : G) (s : St) (m : mem) : Prop :=
  env c s m (own (Some g)) (wz (usp + -48)) tp lo /\ frame c sE s mE m sp []
  /\ (exists j, rw_cells psegs m (usp + -48) [CB 8 j; C8 s3r; C8 s2r; C8 s1r; C8 s0r; C8 ra])
  /\ stk psegs m lo (usp + -48)
  /\ gzh s m A (Some g) /\ g_mode g = GZ_READ /\ gz_er (Some g) /\ rd_ok rd_eof (Some g) s
  /\ same_pos g0 g /\ mem_inv psegs m.

Lemma pf_env0 : 0x60000 <= lo /\ usp < 2 ^ 63 /\ A + GZ_STATE_SIZE <= lo.
Proof.
  destruct (law_img _ _ _ _ _ _ _ HenvE) as [H1 H2]. split; [exact H1|]. split; [exact H2|].
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hb.
  rewrite Forall_forall in Hb. exact (Hb _ (in_gzfp_self addr dblocks iblocks g0)).
Qed.

Lemma pf_spi : bv_unsigned (wz (usp + -48)) = usp + -48.
Proof. pose proof pf_env0 as (H1 & H2 & H3). rewrite unsigned_lit; lia. Qed.

Lemma pf_sp48_mod : bv_unsigned (wz (usp + -48)) mod 16 = 0.
Proof. rewrite pf_spi. pose proof HspE. Z.div_mod_to_equations. lia. Qed.

(** The handle's head and z_stream head in [RFetch]'s form, and the rest of the relation. *)
Lemma pf_rel : forall (s : St) (m : mem) (g : G), gzh s m A (Some g) -> g_mode g = GZ_READ -> gz_er (Some g) ->
  exists nxt inp outp start skip ni no ti to rst ao pad0 pad1 p1 p2,
    rw_cells psegs m A (glk_hd (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                          (g_size g) (g_want g) inp outp (g_direct g) (g_junk g) (g_how g) (g_again g) start
                          (g_eof g) (g_past g) (g_level g) (g_strategy g) rst skip (g_err g) (msg_addr addr g)
                          (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
    /\ rw_cells psegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2)
    /\ rw_cells psegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                             (g_size g) (g_want g) inp outp (g_direct g) (g_how g) start (g_eof g) (g_past g)
                             (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                             (pad0_14 g pad0) pad1)
    /\ gz_fields addr g inp outp nxt start skip ni no (g_how g) (g_eof g) (g_past g) rst ao
    /\ gz_mem psegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ 0 < A /\ A + GZ_STATE_SIZE < 2 ^ 63
    /\ (16 <= length pad0)%nat.
Proof.
  intros s m g [[Hfile Hrel] Hok] Hm Her. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps). subst how eof past.
  rewrite Eain in Hzs.
  exists nxt, inp, outp, start, skip, ni, no, ti, to, rst, ao, pad0, pad1, p1, p2.
  split; [exact (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead)|].
  split; [exact Hzs|]. split; [exact Hhead|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|].
  split; [exact H0|]. split; [exact H1|]. eapply head_cells_pad0_len; exact Hhead.
Qed.

(** gz_fetch's return from 0x205d8 with s1 = [r] and the handle [g]. *)
Lemma pf_ret : forall (g : G) (r : Z) s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pf_hinv g s m -> (r = 0 \/ r = -1) -> look_res (g, r) -> frm0 fc ->
  evt psegs (Qf (g, r) s) (MS (FR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz r) t3 t4 t5 t6) F (wz 0x206dc) fc None m
                              (seg_rom psegs)).
Proof.
  laws. intros g r s m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    (Henv & Hfr & [j FRm] & STK & Hgz & Hm & Her & Hrok & Hpos & MI) Hr Hlr Hfc.
  pose proof pf_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pf_spi as Hspi.
  destruct (pf_rel s m g Hgz Hm Her) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 & pad1 &
    p1 & p2 & GH & ZP & Hhead & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA0 & HA63 & L16).
  assert (STKt : stk psegs m (bv_unsigned (wz (usp + -48))) usp).
  { rewrite Hspi. replace (usp + -48) with (usp - 48) by lia.
    exact (pf_frame_stk m lo usp 48 _ STK FRm eq_refl ltac:(lia)). }
  pose proof (Lpop c s m _ sp (wz (usp + -48)) tp lo sE mE _ Henv HenvE ltac:(rewrite Hspi; lia) STKt) as Henv4.
  eapply evt_mono.
  { eapply gft_ret with (A := A) (lo := lo) (r := r) (j := j); first [exact FRm | exact STK | exact GH | exact MI | lia]. }
  intros ms' (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
  assert (MU' : munch ((lo, usp) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c s m m' _ sp tp lo Henv4 MU' WM MI') as [Henv5 Hfr5].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [exact Henv5|]. split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr5)|]. split; [apply keeps_nil|].
  unfold rd_pos. split; [|split; [exact Hpos| exact Hlr]].
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [exact Hr|]. split; [exact Hm|]. split; [|split; [exact Her| exact Hrok]].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgz| exact Eain| exact MU| exact WM|].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hb.
  change (Forall (fun iv => snd iv <= lo) (gz_fp addr dblocks iblocks g)) in Hb.
  eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
  split; [lia| exact I].
Qed.

(** A round at GZIP from the loop head: next_out / avail_out, gz_decomp; its -1 is passed on, and its 0 (at eof,
    nothing produced) ends the loop with 0. *)
Lemma pf_gzip : forall n (g : G) s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  pf_hinv g s m -> g_how g = GZIP -> frm0 fc ->
  implM psegs (gz_fetch_loop gops gfuel n g) s Qf
    (MS (FR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc None m (seg_rom psegs)).
Proof.
  laws. intros n g s m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 F fc INV Ehow Hfc.
  destruct n as [|n]; [cbn [gz_fetch_loop]; rewrite gunr_munr; apply implM_unr|].
  pose proof INV as (Henv & Hfr & [j FRm] & STK & Hgz & Hm & Her & Hrok & Hpos & MI).
  pose proof pf_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pf_spi as Hspi. pose proof pf_sp48_mod as Hsp48.
  destruct (pf_rel s m g Hgz Hm Her) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 & pad1 &
    p1 & p2 & GH & ZP & Hhead & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA0 & HA63 & L16).
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf).
  assert (Hsz : g_size g <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow in E. unfold GZIP, LOOK in E. lia. }
  assert (Hsz30 : 0 <= g_size g < 2 ^ 30) by lia.
  assert (Hhvg : x_have (g_x g) = 0).
  { destruct Hpos as (_ & _ & _ & P4 & _). rewrite P4. exact Hhv0. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po & Epo & Eoutp).
  assert (Hout_o : In (outp, outp + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. rewrite Eoutp. apply (in_fp addr _ (po, zlen (b_data (g_out g)))).
    apply in_owned_out; [exact Hsz| exact Epo]. }
  pose proof (proj1 (Forall_forall _ _) Hrng _ Hout_o) as Horng. cbn [fst snd] in Horng. unfold zlen in Horng.
  apply pf_model_gzip; [exact Ehow|].
  rewrite Ehow in GH.
  eapply implM_evt.
  { eapply gft_head_gzip with (A := A); first [exact GH | exact ZP | exact MI | lia]. }
  intros ms (a1' & m' & -> & GH' & ZP' & MU & WM & MI').
  (* the stores are the handle's own *)
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -48))) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. rewrite <- Hfile in Hn.
    unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (Lown c s m m' _ _ tp lo Henv MUo WM MI') as [Henv' Hfr'].
  (* the handle gz_decomp gets *)
  assert (GH2 : rw_cells psegs m' A
                  (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                     (g_size g) (g_want g) inp outp (g_direct g) (g_how g) start (g_eof g) (g_past g)
                     (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                     (pad0_14 g pad0) pad1)).
  { apply (pa_rw_cells_eq psegs m m' _ _ Hhead). intros x Hx. rewrite gz_head_size in Hx. apply MU.
    cbn [outside]. split; [lia| exact I]. }
  assert (ZP2 : rw_cells psegs m' (addr (g_self g) + GZ_OFF_STRM)
                  (zs_head ni (s_ain (g_strm (pf_gz g))) ti outp (g_size g * 2) to p1 p2)).
  { rewrite <- Hfile. change (s_ain (g_strm (pf_gz g))) with (s_ain (g_strm g)). rewrite Eain. exact ZP'. }
  rewrite Hfile in GH2, Hz.
  assert (Hrel2 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) (pf_gz g)).
  { refine (gz_rel_hz psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
              m m' g (pf_gz g) nxt inp outp start skip ni ni outp ti to (g_how g) (g_eof g) (g_past g) rst (g_size g * 2)
              pad0 pad1 p1 p2 nxt start skip no (g_how g) (g_eof g) (g_past g) rst ao Hfields Hmem Hz Hdisj Hrng
              _ WM GH2 ZP2 _ Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    - eapply munch_weaken; [|exact MU]. intros x Hx. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx.
      cbn [outside] in Hx |- *. destruct Hx as [Hx _]. rewrite <- Hfile in Hx. split; [lia| exact I].
    - eapply pf_fields_gz; [exact Hfields| exact Hm]. }
  assert (Hgza : gzh s m' A (Some (pf_gz g))).
  { split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|].
    intros g1 E. injection E as <-. split; [apply pf_ok_gz; [exact Hgok| lia]| split; assumption]. }
  pose proof (pa_zs_outP m' _ _ _ _ _ _ _ _ _ ZP') as Hc2.
  pose proof (DECOMP (pf_gz g) A outp false Ehow Hhvg ltac:(change (g_size g * 2 < 2 ^ 31); lia)
                ltac:(lia)) as DC.
  unfold gz_contract, call_contract in DC.
  change (wz GDC_DECOMP) with (wz (gzio_pc FGz_decomp)).
  eapply implM_mono.
  { eapply DC; [exact Henv' | | rewrite Hspi; lia | exact Hsp48 | exact Hfc].
    cbv beta. split; [| exact Hc2]. split; [split; [exact Hgza| reflexivity]|]. split; [exact Hm|].
    split; [intros g1 E Hm1; injection E as <-; exact (Her g eq_refl Hm1)|].
    intros g1 E Hm1. injection E as <-. exact (Hrok g eq_refl Hm1). }
  intros [[gb acc] rb] s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m'' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & ((Hres & Hpos1 & Hlr1) & Heof1 & Hacc)).
  destruct Hres as (Ea0 & Hrr & Hm1 & Hgz2 & Her1 & Hrok1).
  cbn [fst snd] in Ea0, Hrr, Hm1, Hgz2, Her1, Hrok1, Hpos1, Hlr1, Heof1, Hacc, Henv2.
  rewrite pa_gzw_wz in Ea0. subst k3.
  rewrite ret_pc_even by (unfold PC_GFT_DECOMP; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (FRm' : rw_cells psegs m' (usp + -48) [CB 8 j; C8 s3r; C8 s2r; C8 s1r; C8 s0r; C8 ra]).
  { apply (pa_rw_cells_eq psegs m m' _ _ FRm). intros x Hx. apply MU. cbn [outside].
    cbn [cells_size csize Nat.add] in Hx. unfold GZ_STATE_SIZE in HAlo. split; [lia| exact I]. }
  assert (T1 : pf_hinv gb s' m'').
  { split; [exact Henv2|].
    split.
    { eapply Ltrans; [eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr'| rewrite Hspi; lia| intros x Hx; exact Hx]]|].
      eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x Hx; exact Hx]. }
    split; [exists j; apply (pa_rw_cells_eq psegs m' m'' _ _ FRm'); intros x Hx;
            eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I]|].
    split; [pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2; rewrite Hspi in S2; exact S2|].
    split; [exact Hgz2|]. split; [exact Hm1|]. split; [exact Her1|]. split; [exact Hrok1|].
    split; [exact (same_pos_trans g0 (pf_gz g) gb Hpos Hpos1)| exact MI2]. }
  destruct (pf_rel s' m'' gb Hgz2 Hm1 Her1) as (nxt' & inp' & outp' & start' & skip' & ni' & no' & ti' & to' & rst' &
    ao' & pad0' & pad1' & p1' & p2' & GHb & ZPb & _ & _ & _ & _ & _ & _ & _ & Hgokb & _).
  pose proof Hgokb as (Hhvb & _ & _ & _ & _ & _ & _ & _ & _ & _ & Heofb & _). unfold in_int in Heofb.
  cbn [fst snd].
  split.
  - (* gz_decomp's -1 *)
    intros Erm. subst rb.
    eapply evt_cut; [eapply gft_dc_m1; exact MI2|]. intros ms ->.
    apply (pf_ret gb (-1) s' m''); [exact T1| right; reflexivity| exact Hlr1| exact Hfc'].
  - (* its 0: at eof with nothing produced, so the loop test returns 0 *)
    intros Nrm. destruct Hrr as [Er0|Er1]; [subst rb| exfalso; exact (Nrm Er1)].
    specialize (Heof1 eq_refl).
    destruct (Her1 gb eq_refl Hm1) as (_ & _ & Eainb & _).
    assert (Ehvb : x_have (g_x gb) = 0).
    { destruct Hpos1 as (_ & _ & _ & P4 & _). rewrite P4. exact Hhvg. }
    split; [rewrite Ehvb, Heof1, Eainb; reflexivity|].
    eapply evt_cut; [eapply gft_dc_go; exact MI2|]. intros ms ->.
    eapply evt_cut.
    { eapply gft_test_ret with (A := A);
        first [exact GHb | exact ZPb | (right; split; [rewrite Heof1; lia| reflexivity]) | exact MI2 | lia]. }
    intros ms (a0'' & ->).
    apply (pf_ret gb 0 s' m''); [exact T1| left; reflexivity| exact Hlr1| exact Hfc'].
Qed.

(** A round at LOOK from the loop head: gz_look; -1 is passed on, LOOK returns 0, and a 'G' handle (now GZIP) goes
    to the loop test: at eof 0, else a round at GZIP. *)
Lemma pf_look : forall n (g : G) s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  pf_hinv g s m -> g_how g = LOOK -> frm0 fc ->
  implM psegs (gz_fetch_loop gops gfuel n g) s Qf
    (MS (FR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc None m (seg_rom psegs)).
Proof.
  laws. intros n g s m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 F fc INV Ehow Hfc.
  destruct n as [|n]; [cbn [gz_fetch_loop]; rewrite gunr_munr; apply implM_unr|].
  pose proof INV as (Henv & Hfr & [j FRm] & STK & Hgz & Hm & Her & Hrok & Hpos & MI).
  pose proof pf_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pf_spi as Hspi. pose proof pf_sp48_mod as Hsp48.
  destruct (pf_rel s m g Hgz Hm Her) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 & pad1 &
    p1 & p2 & GH & ZP & _ & _ & _ & _ & _ & _ & Hfile & Hgok & HA0 & HA63 & L16).
  assert (Hhvg : x_have (g_x g) = 0).
  { destruct Hpos as (_ & _ & _ & P4 & _). rewrite P4. exact Hhv0. }
  apply pf_model_look; [exact Ehow|].
  rewrite Ehow in GH.
  eapply implM_evt; [eapply gft_head_look with (A := A); first [exact GH | exact MI]|]. intros ms ->.
  pose proof (LOOKC g A Hhvg) as LK. unfold gz_contract, call_contract in LK.
  change (wz GZ_LOOK) with (wz (gzio_pc FGz_look)).
  eapply implM_mono.
  { eapply LK; [exact Henv| | rewrite Hspi; lia| exact Hsp48| exact Hfc].
    cbv beta. unfold rd_live. exact (conj (conj Hgz eq_refl) (conj Hm (conj Her Hrok))). }
  intros [ga ra2] s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m'' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & (Hres & Hpos1 & Hlr1)).
  destruct Hres as (Ea0 & Hrr & Hm1 & Hgz2 & Her1 & Hrok1).
  cbn [fst snd] in Ea0, Hrr, Hm1, Hgz2, Her1, Hrok1, Hpos1, Hlr1, Henv2.
  rewrite pa_gzw_wz in Ea0. subst k3.
  rewrite ret_pc_even by (unfold PC_GFT_LOOK; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (T1 : pf_hinv ga s' m'').
  { split; [exact Henv2|].
    split; [eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x Hx; exact Hx]]|].
    split; [exists j; apply (pa_rw_cells_eq psegs m m'' _ _ FRm); intros x Hx;
            eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I]|].
    split; [pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2; rewrite Hspi in S2; exact S2|].
    split; [exact Hgz2|]. split; [exact Hm1|]. split; [exact Her1|]. split; [exact Hrok1|].
    split; [exact (same_pos_trans g0 g ga Hpos Hpos1)| exact MI2]. }
  destruct (pf_rel s' m'' ga Hgz2 Hm1 Her1) as (nxt' & inp' & outp' & start' & skip' & ni' & no' & ti' & to' & rst' &
    ao' & pad0' & pad1' & p1' & p2' & GHa & ZPa & _ & _ & _ & _ & _ & _ & _ & Hgoka & _).
  pose proof Hgoka as (Hhva & _ & _ & _ & _ & _ & _ & _ & Hhwa & _ & Heofa & _). unfold in_int in Hhwa, Heofa.
  destruct (Her1 ga eq_refl Hm1) as (ELa & _ & Eaina & _).
  assert (Ehva : x_have (g_x ga) = 0).
  { destruct Hpos1 as (_ & _ & _ & P4 & _). rewrite P4. exact Hhvg. }
  cbn [fst snd].
  split; [exact Hrr|]. split; [|split].
  - (* -1 *)
    intros Erm. subst ra2.
    eapply evt_cut; [eapply gft_look_m1; exact MI2|]. intros ms ->.
    apply (pf_ret ga (-1) s' m''); [exact T1| right; reflexivity| exact Hlr1| exact Hfc'].
  - (* still LOOK: 0 *)
    intros E0 Eh. subst ra2. rewrite Eh in GHa.
    eapply evt_cut; [eapply gft_look_look with (A := A); first [exact GHa | exact MI2 | lia]|].
    intros ms (a0'' & ->).
    apply (pf_ret ga 0 s' m''); [exact T1| left; reflexivity| exact Hlr1| exact Hfc'].
  - (* a 'G' handle, now GZIP: the loop test *)
    intros E0 Eh. subst ra2.
    assert (Ehg : g_how ga = GZIP) by (destruct ELa as [E|(E & _)]; [contradiction| exact E]).
    rewrite Ehva, Eaina.
    destruct (Z.eq_dec (g_eof ga) 0) as [Ef|Ef].
    + (* no eof yet: decompress *)
      rewrite Ef. change ((0 =? 0) && ((0 =? 0) || negb (0 =? 0))) with true. cbv beta iota.
      eapply implM_evt.
      { eapply gft_look_go with (A := A); first [exact GHa | (rewrite Ehg; unfold GZIP; lia) | exact MI2 | lia]. }
      intros ms (a0'' & ->).
      rewrite Ehva in GHa.
      eapply implM_evt.
      { eapply gft_test_loop with (A := A); first [exact GHa | exact ZPa | (left; exact Ef) | exact MI2 | lia]. }
      intros ms (a0''' & ->).
      apply (pf_gzip n ga s' m''); [exact T1| exact Ehg| exact Hfc'].
    + (* eof: 0 *)
      replace (g_eof ga =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ef).
      change ((0 =? 0) && (false || negb (0 =? 0))) with false. cbv beta iota.
      eapply evt_cut.
      { eapply gft_look_go with (A := A); first [exact GHa | (rewrite Ehg; unfold GZIP; lia) | exact MI2 | lia]. }
      intros ms (a0'' & ->).
      eapply evt_cut.
      { eapply gft_test_ret with (A := A);
          first [exact GHa | exact ZPa | (right; split; [exact Ef| reflexivity]) | exact MI2 | lia]. }
      intros ms (a0''' & ->).
      apply (pf_ret ga 0 s' m''); [exact T1| left; reflexivity| exact Hlr1| exact Hfc'].
Qed.

Hypothesis HgfE : gzh sE mE A (Some g0).
Hypothesis Hmode0 : g_mode g0 = GZ_READ.
Hypothesis Her0 : gz_er (Some g0).
Hypothesis Hrok0 : rd_ok rd_eof (Some g0) sE.

(** gz_fetch from its entry. *)
Lemma pf_main : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  frm0 fc ->
  implM psegs (gz_fetch gops gfuel g0) sE Qf
    (MS (mkR ra sp gp tp t0 t1 t2 s0r s1r (wz A) a1 a2 a3 a4 a5 a6 a7 s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 t3 t4 t5 t6)
        F (wz GZ_FETCH) fc None mE (seg_rom psegs)).
Proof.
  laws. intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hfc.
  pose proof pf_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pf_spi as Hspi.
  pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI0. pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK0.
  destruct (pf_rel sE mE g0 HgfE Hmode0 Her0) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 &
    pad1 & p1 & p2 & GH & ZP & _ & _ & _ & _ & _ & _ & Hfile & Hgok & HA0 & HA63 & L16).
  destruct (Her0 g0 eq_refl Hmode0) as (EL & _ & Eain & _ & _ & _ & _ & _ & Herr & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hie & _ & _ & _ & _ & _ & _ &
                      _ & Hag).
  unfold in_int in Hie, Hag.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hb.
  unfold gz_fetch.
  destruct (negb ((g_err g0 =? Z_OK) || (g_err g0 =? Z_BUF_ERROR)) && (g_again g0 =? 0)) eqn:Ent.
  - (* a serious error, no stall: -1 at once *)
    apply andb_true_iff in Ent. destruct Ent as [E1 E2]. apply negb_true_iff, orb_false_iff in E1.
    destruct E1 as [Eo Eb]. apply Z.eqb_neq in Eo, Eb. apply Z.eqb_eq in E2.
    apply pf_implM_gret.
    eapply evt_mono.
    { eapply gft_entry_m1 with (A := A) (lo := lo);
        first [exact STK0 | exact GH | exact MI0 | exact E2 | (unfold Z_BUF_ERROR in Eb; exact Eb)
               | (unfold Z_OK in Eo; exact Eo) | lia]. }
    intros ms' (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    assert (MU' : munch ((lo, usp) :: fp_of addr (own (Some g0))) mE m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c sE mE m' _ sp tp lo HenvE MU' WM MI') as [Henv5 Hfr5].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv5|]. split; [exact Hfr5|]. split; [apply keeps_nil|].
    unfold rd_pos. split; [|split; [exact (same_pos_refl g0)|]].
    + unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
      split; [right; reflexivity|]. split; [exact Hmode0|]. split; [|split; [exact Her0| exact Hrok0]].
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact HgfE| exact Eain| exact MU| exact WM|].
      eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I].
    + unfold look_res. cbn [fst snd]. split; [intros E; discriminate E| intros _; split; assumption].
  - (* the loop *)
    assert (Hgo : g_err g0 = -5 \/ g_err g0 = 0 \/ g_again g0 <> 0).
    { apply andb_false_iff in Ent. destruct Ent as [E|E].
      - apply negb_false_iff, orb_true_iff in E. destruct E as [E|E]; apply Z.eqb_eq in E;
          [right; left; exact E| left; exact E].
      - right; right. apply Z.eqb_neq in E. exact E. }
    eapply implM_evt.
    { eapply gft_entry_go with (A := A) (lo := lo);
        first [exact STK0 | exact GH | exact MI0 | exact Hgo | lia]. }
    intros ms (a0' & a1' & m1 & j & -> & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
    assert (MU1' : munch ((lo, usp) :: fp_of addr (own (Some g0))) mE m1).
    { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    assert (T0 : pf_hinv g0 sE m1).
    { split; [apply (Lpush c sE mE m1 _ sp _ tp lo HenvE); [rewrite Hspi; lia| exact MU1'| exact WM1| exact MI1]|].
      split; [apply (Lloc c sE mE m1 sp [] lo MU1 WM1); exists (own (Some g0)), tp, lo; split; [exact HenvE| lia]|].
      split; [exists j; exact FR1|]. split; [exact STK1|].
      split.
      { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact HgfE| exact Eain| exact MU1| exact WM1|].
        eapply Forall_impl; [| exact Hb]. intros [x y] Hxy. cbn [fst snd disjoint_from] in *. split; [lia| exact I]. }
      split; [exact Hmode0|]. split; [exact Her0|]. split; [exact Hrok0|].
      split; [exact (same_pos_refl g0)| exact MI1]. }
    destruct EL as [Ehow|(Ehow & _ & _)].
    + exact (pf_look gfuel g0 sE m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc T0 Ehow Hfc).
    + exact (pf_gzip gfuel g0 sE m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc T0 Ehow Hfc).
Qed.

End Run.

Theorem gz_fetch_ok :
  gz_fetch_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof.
  unfold gz_fetch_stmt, gz_contract, call_contract. intros g file Hhave.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Hmode & Her & Hrok).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. subst file a0.
  change (wz (gzio_pc FGz_fetch)) with (wz GZ_FETCH).
  eapply pf_main; eassumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* gzdirect                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma pf_model_direct_look : forall (g : G) s (Q : option G * Z -> St -> machine_state -> Prop) ms,
  g_mode g = GZ_READ -> g_how g = LOOK -> x_have (g_x g) = 0 ->
  implM psegs (gz_look gops gfuel g) s
    (fun z s' ms' => evt psegs (Q (Some (gz_skip_have (fst z)),
                                   if g_direct (gz_skip_have (fst z)) =? 1 then 1 else 0) s') ms') ms ->
  implM psegs (gzdirect gops gfuel (Some g)) s Q ms.
Proof.
  intros g s Q ms Hm Hh Hx H. unfold gzdirect. rewrite Hm, Hh, Hx.
  replace ((GZ_READ =? GZ_READ) && (LOOK =? LOOK) && (0 =? 0)) with true by reflexivity. cbv beta iota.
  apply pf_implM_gbind'. apply pf_implM_gbind'. eapply implM_mono; [exact H|]. intros [ga ra] s' ms' Hev.
  cbv beta iota. apply pf_implM_gret. apply evt_done. cbv beta. apply pf_implM_gret. exact Hev.
Qed.

Lemma pf_model_direct_no : forall (g : G) s (Q : option G * Z -> St -> machine_state -> Prop) ms,
  ~ (g_mode g = GZ_READ /\ g_how g = LOOK /\ x_have (g_x g) = 0) ->
  evt psegs (Q (Some g, if g_direct g =? 1 then 1 else 0) s) ms ->
  implM psegs (gzdirect gops gfuel (Some g)) s Q ms.
Proof.
  intros g s Q ms Hn H. unfold gzdirect.
  destruct ((g_mode g =? GZ_READ) && (g_how g =? LOOK) && (x_have (g_x g) =? 0)) eqn:E.
  - exfalso. apply Hn. apply andb_true_iff in E. destruct E as [E E3]. apply andb_true_iff in E. destruct E as [E1 E2].
    apply Z.eqb_eq in E1, E2, E3. tauto.
  - apply pf_implM_gbind'. apply pf_implM_gret. apply evt_done. cbv beta. apply pf_implM_gret. exact H.
Qed.

(** A read handle in the empty-read state meets [api_ok]. *)
Lemma pf_api_read : forall g : G, gz_er (Some g) -> g_mode g = GZ_READ -> api_ok (Some g).
Proof.
  intros g Her Hm g1 E. injection E as <-. destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  split; [intros Ha; exfalso; exact (Ha Eain)|].
  split; [intros Hw; exfalso; rewrite Hm in Hw; discriminate Hw| exact (Her g eq_refl)].
Qed.

Theorem gzdirect_ok :
  gzdirect_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof.
  unfold gzdirect_stmt, gz_contract, call_contract. intros f file Hapi. pose proof (api_er f Hapi) as Her.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Hrok). laws.
  change (wz (gzio_pc FGzdirect)) with (wz GZ_DIRECT).
  destruct f as [g|].
  2: { (* NULL: 0 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzdirect. apply pf_implM_gret. eapply evt_mono; [apply gdr_null|]. intros ms' ->.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [|intros g' E; discriminate E].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact I]|].
    split; [lia|]. split; [exact (gz_step_same None 0 ltac:(lia))|]. intros g' E; discriminate E. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & _).
  unfold in_int in Ok4, Ok8, Ok9.
  assert (Hdec : (g_mode g = GZ_READ /\ g_how g = LOOK /\ x_have (g_x g) = 0)
                 \/ ~ (g_mode g = GZ_READ /\ g_how g = LOOK /\ x_have (g_x g) = 0)).
  { destruct (Z.eq_dec (g_mode g) GZ_READ); destruct (Z.eq_dec (g_how g) LOOK);
      destruct (Z.eq_dec (x_have (g_x g)) 0); tauto. }
  destruct Hdec as [(Hmode & Ehow & Hx)|Hno].
  - (* a fresh read handle: look first *)
    apply pf_model_direct_look; [exact Hmode| exact Ehow| exact Hx|].
    destruct (pf_rel g s m g Hf0 Hmode Her) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 &
      pad1 & p1 & p2 & GH & ZP & _ & _ & _ & _ & _ & _ & _ & _ & HA0 & HA63 & L16).
    destruct (Her g eq_refl Hmode) as (_ & _ & Eain & _).
    rewrite Hx, Ehow in GH.
    eapply implM_evt.
    { eapply gdr_to_look with (A := addr (g_self g)) (lo := lo); first [exact STK | exact GH | exact Hmode | exact MI | lia]. }
    intros ms1 Hat.
    destruct Hat as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                     -> & FR & STK1 & GH1 & MU1 & WM1 & MI1).
    assert (Hsp' : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp - 16) by (rewrite unsigned_lit; lia).
    assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m1).
    { eapply munch_weaken; [|exact MU1]. intros x Hx'. cbn [outside] in Hx' |- *. destruct Hx' as [Hx' _].
      split; [exact Hx'| exact I]. }
    pose proof (Lpush c s m m1 _ sp (wz (bv_unsigned sp + -16)) tp lo Henv ltac:(rewrite Hsp'; lia) MU1' WM1 MI1)
      as Henv1.
    pose proof (Lloc c s m m1 sp [] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
    assert (Hgf1 : gzh s m1 (addr (g_self g)) (Some g)).
    { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hf0| exact Eain| exact MU1| exact WM1|].
      eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I]. }
    pose proof (LOOKC g (addr (g_self g)) Hx) as LK. unfold gz_contract, call_contract in LK.
    eapply implM_mono.
    { change (wz GZ_LOOK) with (wz (gzio_pc FGz_look)).
      eapply LK; [exact Henv1| | rewrite Hsp'; lia| |exact Hfc].
      - cbv beta. unfold rd_live. exact (conj (conj Hgf1 eq_refl) (conj Hmode (conj Her Hrok))).
      - rewrite Hsp'. rewrite <- (Z.mod_add (bv_unsigned sp - 16) 1 16) by lia.
        replace (bv_unsigned sp - 16 + 1 * 16) with (bv_unsigned sp) by lia. exact Hsp. }
    intros [ga ra'] s' ms' Hpost. unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
    destruct Hres as [(Ec0 & Hr & Hmga & Hgfa & Hera & Hroka) [Hposa _]].
    cbn [fst snd] in Ec0, Hr, Hmga, Hgfa, Hera, Hroka, Hposa, Henv2.
    rewrite ret_pc_even by (unfold PC_GDR_LOOK; lia).
    assert (Ehva : x_have (g_x ga) = 0) by (destruct Hposa as (_ & _ & _ & P4 & _); rewrite P4; exact Hx).
    destruct (pf_rel g s' m2 ga Hgfa Hmga Hera) as (nx & ip & op & st & sk & ni' & no' & ti' & to' & rs & ao' & q0 & q1 &
      r1 & r2 & GHa & ZPa & Hheada & Hfa & Hmema & Hza & Hdisja & Hrnga & Hfilea & Hgoka & _ & _ & L16a).
    pose proof Hgoka as (_ & _ & _ & _ & _ & _ & _ & Okd & _ & _ & _ & _ & _ & _ & _ & Oks & Okk & _).
    unfold in_int in Okd.
    pose proof Hfa as (_ & _ & _ & _ & _ & Esk & _).
    cbn [fst snd]. rewrite (pf_skip_have0 ga Ehva ltac:(lia) Okk).
    destruct (Hera ga eq_refl Hmga) as (_ & _ & Eaina & _).
    assert (FRE : forall x : word, bv_unsigned sp + -16 <= bv_unsigned x <
                    bv_unsigned sp + -16 + Z.of_nat (cells_size [C8 s0; C8 ra]) -> m2 x = m1 x).
    { intros x Hx'. eapply Labove; [exact Hfr2| rewrite Hsp'; lia| exact I]. }
    pose proof (pa_rw_cells_eq psegs m1 m2 _ _ FR FRE) as FR2.
    pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite Hsp' in STK2.
    replace (bv_unsigned sp - 16) with (bv_unsigned sp + -16) in STK2 by lia.
    pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
    rewrite Ehva in GHa.
    eapply evt_mono.
    { eapply gdr_after_look0 with (A := addr (g_self g)) (lo := lo);
        first [exact FR2 | exact STK2 | exact GHa | exact MI2 | lia]. }
    intros ms3 H3.
    destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                    -> & MU3 & WM3 & MI3 & STK3 & GH3).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
    pose proof (pf_frame_stk m2 lo (bv_unsigned sp) 16 _ STK2 FR2 eq_refl ltac:(lia)) as STKt.
    pose proof (Lpop c s' m2 _ sp (wz (bv_unsigned sp + -16)) tp lo s m _ Henv2 Henv ltac:(rewrite Hsp'; lia)
                  ltac:(rewrite Hsp'; exact STKt)) as Henv4.
    assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some ga))) m2 m3).
    { eapply munch_weaken; [|exact MU3]. intros x Hx'. cbn [outside] in Hx' |- *. destruct Hx' as [_ Hx'].
      split; [|exact I]. change (fp_of addr (own (Some ga))) with (gz_fp addr dblocks iblocks ga) in Hx'.
      pose proof (outside_in _ _ _ _ Hx' (in_gzfp_self addr dblocks iblocks ga)) as Hn. rewrite <- Hfilea in Hn.
      unfold GZ_STATE_SIZE in Hn. lia. }
    destruct (Lown c s' m2 m3 _ sp tp lo Henv4 MU3' WM3 MI3) as [Henv5 Hfr5].
    split; [exact Henv5|].
    pose proof (Lmono c s s' m1 m2 sp (wz (bv_unsigned sp + -16)) [] [] Hfr2 ltac:(rewrite Hsp'; lia) (fun x H => H))
      as Fr2.
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Fr1 Fr2) Hfr5)|].
    split; [apply keeps_nil|].
    cbn [fst snd]. split; [|exact Hroka].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity|]|].
    { (* the handle at m3: gzdirect's skip_have stored the same head words *)
      pose proof Hgfa as [_ Hoka]. split; [split; [exact Hfilea|]| exact Hoka].
      pose proof (glk_hd_to ga m3 (addr (g_self g)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (g_seek ga) _ _ q0 q1 Hmga L16a GH3)
        as GH3'.
      assert (GH3'' : rw_cells psegs m3 (addr (g_self ga)) (head_cells addr ga nx ip op st sk (g_how ga) (g_eof ga)
                                                              (g_past ga) rs q0 q1)).
      { unfold head_cells. rewrite Ehva, <- Hfilea. exact GH3'. }
      assert (ZP3 : rw_cells psegs m3 (addr (g_self ga) + GZ_OFF_STRM) (zs_head ni' (s_ain (g_strm ga)) ti' no' ao' to' r1 r2)).
      { rewrite Eaina, <- Hfilea. apply (pa_rw_cells_eq psegs m2 m3 _ _ ZPa). intros x Hx'. apply MU3. cbn [outside].
        rewrite zs_head_size in Hx'. split; [lia| exact I]. }
      rewrite Hfilea in Hza |- *.
      refine (gz_rel_hz psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                m2 m3 ga ga nx ip op st sk ni' ni' no' ti' to' (g_how ga) (g_eof ga) (g_past ga) rs ao' q0 q1 r1 r2
                nx st sk no' (g_how ga) (g_eof ga) (g_past ga) rs ao' Hfa Hmema Hza Hdisja Hrnga _ WM3 GH3'' ZP3 Hfa
                Eaina eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      eapply munch_weaken; [|exact MU3]. intros x Hx'. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx'.
      cbn [outside] in Hx' |- *. destruct Hx' as [Hx' _]. rewrite <- Hfilea in Hx'. split; [lia| exact I]. }
    split; [destruct (g_direct ga =? 1); lia|]. split; [|exact (pf_api_read ga Hera Hmga)].
    split; [intros E; discriminate E|]. intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hmga; exact (eq_sym Hmode)|]. split; [exact (same_pos_fd g ga Hposa)|].
    rewrite (same_pos_used g ga Hposa), (proj1 Hposa). lia.
  - (* not a fresh read handle: direct == 1 *)
    apply pf_model_direct_no; [exact Hno|].
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    pose proof Hfields as Hf1. destruct Hf1 as (_ & _ & _ & Hfrd & _).
    eapply evt_mono.
    { eapply gdr_nolook_gh with (A := addr (g_self g));
        first [exact Hhead | exact MI | lia
              | (intros Hm1; destruct (Hfrd Hm1) as (_ & Ehw & _ & _); rewrite Ehw; lia)
              | (destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hm1|Hm1]; [|left; exact Hm1];
                 destruct (Hfrd Hm1) as (_ & Ehw & _ & _); rewrite Ehw;
                 destruct (Z.eq_dec (g_how g) LOOK) as [Hh1|Hh1]; [right; right| right; left; exact Hh1];
                 intros Hx1; apply Hno; tauto)]. }
    intros ms' (b1 & b2 & ->).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [|exact Hrok].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact Hf0]|].
    split; [destruct (g_direct g =? 1); lia|]. split; [exact (gz_step_same (Some g) 0 ltac:(lia))| exact Hapi].
Qed.

End Fetch.

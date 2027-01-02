(** * GzR.PFetch — gz_fetch's and gzdirect's contracts on the empty file (zlib 1.4;        , 2026-11-07)
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)

    The helper and model lemmas of [GzR.PFetch] (gz_fetch / gzdirect) on minigzip's UBSan image MU, zlib 1.4.

    MgU copy (      , 2026-11-12: a three-way merge of the plain 1.4 GzR/PFetch of union u6 with what        's
    1.3.1 MgU copy changed, H-ubsan U5 (a), 2026-11-04): only the helper and model lemmas are carried to MU
    ([pf_frame_stk], Section RelF's [pf_gz] / [pf_fields_gz] / [pf_ok_gz] / [pf_skip_have0], [pf_implM_gbind'],
    [pf_implM_gret], [laws], [pf_model_direct_look], [pf_model_direct_no], [pf_api_read]). The plain 1.4 walk
    ([pf_model_look], [pf_model_gzip], Section Run, [gz_fetch_ok]: the plain [GzR.RFetch]'s segments, gz_look's and
    gz_decomp's plain contracts) is cut, as the 1.3.1 copy cut [gz_fetch_ok]: no MU consumer uses it, and
    MgU.GzR.PFetchG's general walk covers the empty file. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLook.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RFetch.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PAvail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** A function's frame back to stack. *)
Lemma pf_frame_stk : forall m lo sp n cs,
  stk usegs m lo (sp + - n) -> rw_cells usegs m (sp + - n) cs -> Z.of_nat (cells_size cs) = n -> lo <= sp + - n ->
  stk usegs m (sp - n) sp.
Proof.
  intros m lo sp n cs H1 H2 Hn H3. pose proof (stk_release usegs m lo _ _ H1 H2 H3) as S.
  rewrite Hn in S. replace (sp + - n + n) with sp in S by lia.
  destruct (stk_split usegs m lo (sp - n) sp S ltac:(destruct S as (S0 & S1 & _); lia)) as [_ S2]. exact S2.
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
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis LOOKC :
  gz_look_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rpos := (rd_pos usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Lemma pf_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pf_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(* ------------------------------------------------------------------------- *)
(* gzdirect                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma pf_model_direct_look : forall (g : G) s (Q : option G * Z -> St -> machine_state -> Prop) ms,
  g_mode g = GZ_READ -> g_how g = LOOK -> x_have (g_x g) = 0 ->
  implM usegs (gz_look gops gfuel g) s
    (fun z s' ms' => evt usegs (Q (Some (gz_skip_have (fst z)),
                                   if g_direct (gz_skip_have (fst z)) =? 1 then 1 else 0) s') ms') ms ->
  implM usegs (gzdirect gops gfuel (Some g)) s Q ms.
Proof.
  intros g s Q ms Hm Hh Hx H. unfold gzdirect. rewrite Hm, Hh, Hx.
  replace ((GZ_READ =? GZ_READ) && (LOOK =? LOOK) && (0 =? 0)) with true by reflexivity. cbv beta iota.
  apply pf_implM_gbind'. apply pf_implM_gbind'. eapply implM_mono; [exact H|]. intros [ga ra] s' ms' Hev.
  cbv beta iota. apply pf_implM_gret. apply evt_done. cbv beta. apply pf_implM_gret. exact Hev.
Qed.

Lemma pf_model_direct_no : forall (g : G) s (Q : option G * Z -> St -> machine_state -> Prop) ms,
  ~ (g_mode g = GZ_READ /\ g_how g = LOOK /\ x_have (g_x g) = 0) ->
  evt usegs (Q (Some g, if g_direct g =? 1 then 1 else 0) s) ms ->
  implM usegs (gzdirect gops gfuel (Some g)) s Q ms.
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

(*         minigzip S1: minigzip links no gzdirect: gzdirect_ok cut (150 lines) *)

End Fetch.

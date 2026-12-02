(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes
  RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface IcptSpec D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzReadContractsA GzLibContractsA GzKeepA WalkA
  KitA GzReadKitA GzSkipKitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import KitAW GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import PGzungetcA PGzgetsOkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require PGzfetchA PGzlookA PGzavailA PGzdecompA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require RLook PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require Import PGz_readAW1 PGz_readAW2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzErrno14A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.


(** gz_read's result from its loop's (zlib 1.4): past := 1 when bytes are still wanted and eof is set. *)
Definition pr_fin14 {ptr DS IS : Type} (x : gzst ptr DS IS * list Z * Z) : gzst ptr DS IS * list Z :=
  (if negb (snd x =? 0) && negb (g_eof (fst (fst x)) =? 0) then set_past 1 (fst (fst x)) else fst (fst x), snd (fst x)).

(** An array where the memory is the same is still an array (PGzgetsOkA's [gA_u8arr_agree], at the top level). *)
Lemma grA_u8arr_agree : forall (m m' : mem) a bs, u8arr asegs m a bs ->
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> m' x = m x) -> u8arr asegs m' a bs.
Proof.
  intros m m' a bs [[H0 [H1 H2]] [_ [_ H3]]] E.
  split; (split; [exact H0| split; [exact H1|]]).
  - intros i Hi. unfold mrd. rewrite (E (wa (a + Z.of_nat i))) by (rewrite wa_unsigned by lia; lia). exact (H2 i Hi).
  - intros i Hi. unfold wview. rewrite (E (wa (a + i))) by (rewrite wa_unsigned by lia; lia). exact (H3 i Hi).
Qed.

(** The empty array. *)
Lemma grA_u8arr_nil : forall (m : mem) a, 0 <= a <= 2 ^ 64 -> u8arr asegs m a [].
Proof.
  intros m a H. split; [apply bytes_at_nil; exact H|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

(** The handle after gz_read's direct GZIP arm stored avail_out (the caller's count; next_out is the caller's buffer),
    and after gz_decomp produced nothing (plain GzR/PRead's [pr_aout_ok] / [pr_aout_er] / [pr_aout_fields] /
    [pr_dec0], here: image-free). *)
Section Aout.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.

Local Ltac ar_rec g :=
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast
                 glevel gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [set_pos set_have set_xnext set_x set_aout set_strm g_self g_x g_mode g_fd g_path g_size g_want g_in g_out
       g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm
       s_src s_ain s_nout s_aout s_z x_have x_next x_pos] in *.

Lemma grA_aout_ok : forall (g : G) k, gz_ok g -> g_mode g = GZ_READ -> 0 <= k < 2 ^ 32 -> gz_ok (set_aout k g).
Proof.
  intros g k H Hm Hk. unfold gz_ok in *. ar_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj _
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
  split; [exact Hk| intros N; exfalso; exact (N Hm)].
Qed.

Lemma grA_aout_er : forall (g : G) k, gz_er (Some g) -> gz_er (Some (set_aout k g)).
Proof. intros g k H g1 E Hm. injection E as <-. ar_rec g. exact (H _ eq_refl Hm). Qed.

Lemma grA_aout_fields : forall (g : G) k inp outp nxt start skip ni no how eof past rst ao no' ao',
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (set_aout k g) inp outp nxt start skip ni no' how eof past rst ao'.
Proof.
  intros g k inp outp nxt start skip ni no how eof past rst ao no' ao' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _ & H9) Hm.
  unfold gz_fields, out_live, comp_live in *. ar_rec g.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ H9)))))))).
  intros (_ & Hc & _). exfalso. rewrite Hm in Hc. unfold GZ_READ, GZ_WRITE in Hc. lia.
Qed.

Lemma grA_dec0 : forall g : G, x_have (g_x g) = 0 -> set_pos (x_pos (g_x g) + x_have (g_x g)) (set_have 0 g) = g.
Proof. intros g H. ar_rec g. subst gh. rewrite Z.add_0_r. reflexivity. Qed.

End Aout.

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

Section Model.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.

Local Notation implMA := (implMA asegs node nstep obsF).

Lemma grm_gbind : forall {A B} (x : @M St A) (f : A -> @M St B) s Q c,
  implMA x s (fun a s' c' => implMA (f a) s' Q c') c -> implMA (gbind gops x f) s Q c.
Proof. intros A B x f s Q c H. rewrite gbind_mbind. exact (implMA_bindK nstep Hnobs x f s Q c H). Qed.

Lemma grm14_unr : forall (g : G) len acc s (Q : G * list Z * Z -> St -> config -> Prop) c,
  implMA (gz_read_loop gops gfuel 0 g len acc) s Q c.
Proof. intros g len acc s Q c. cbn [gz_read_loop]. rewrite gunr_munr. apply implMA_unr. Qed.

(** Each arm leaves the model's [ret] of the arm's result as [implMA (mret _)]: the machine still has to return. *)

(** Bytes in out: k = min(len, x.have) of them copied; the loop ends when no more are wanted or an error is set
    (a deferred one), else it goes on. *)
Lemma grm14_cpy : forall n (g : G) len acc s Q c, 0 < len < 2 ^ 31 -> x_have (g_x g) <> 0 ->
  (if (len - Z.min len (x_have (g_x g)) =? 0) || negb (g_err g =? Z_OK)
   then implMA (mret (pr_upd g (Z.min len (x_have (g_x g))),
                      acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))),
                      len - Z.min len (x_have (g_x g)))) s Q c
   else implMA (gz_read_loop gops gfuel n (pr_upd g (Z.min len (x_have (g_x g)))) (len - Z.min len (x_have (g_x g)))
                  (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))))) s Q c) ->
  implMA (gz_read_loop gops gfuel (S n) g len acc) s Q c.
Proof.
  intros n g len acc s Q c Hl Hh H. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv iota. unfold pr_upd in H.
  change (g_err (set_pos (x_pos (g_x g) + Z.min len (x_have (g_x g)))
                   (set_have (x_have (g_x g) - Z.min len (x_have (g_x g)))
                      (set_xnext (x_next (g_x g) + Z.min len (x_have (g_x g))) g)))) with (g_err g).
  destruct ((len - Z.min len (x_have (g_x g)) =? 0) || negb (g_err g =? Z_OK)); [rewrite gret_mret; exact H| exact H].
Qed.

(** None in out, at the end of the input: inside a gzip member with no error yet, "unexpected end of file"
    (Z_BUF_ERROR) first; the loop ends with all of [len] still wanted. *)
Lemma grm14_end : forall n (g : G) len acc s Q c, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implMA (if (g_how g =? GZIP) && (g_err g =? Z_OK)
          then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof) else gret gops g) s
    (fun g' s' c' => implMA (mret (g', acc, len)) s' Q c') c ->
  implMA (gz_read_loop gops gfuel (S n) g len acc) s Q c.
Proof.
  intros n g len acc s Q c Hh He Ha H. cbn [gz_read_loop]. cbv zeta.
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb].
  apply grm_gbind. eapply implMA_mono; [exact H|]. intros g' s' c' H'. cbv beta.
  rewrite gret_mret. exact H'.
Qed.

(** None in out, eof clear, how = LOOK or fewer bytes wanted than out holds: gz_fetch; a failure that left
    nothing ends the loop, else it goes on. *)
Lemma grm14_fetch : forall n (g : G) len acc s Q c, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 -> g_eof g = 0 ->
  (g_how g = LOOK \/ len < g_size g * 2) ->
  implMA (gz_fetch gops gfuel g) s
    (fun r s' c' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then implMA (mret (fst r, acc, len)) s' Q c'
                    else implMA (gz_read_loop gops gfuel n (fst r) len acc) s' Q c') c ->
  implMA (gz_read_loop gops gfuel (S n) g len acc) s Q c.
Proof.
  intros n g len acc s Q c Hl Hh He Hsel H. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh, He. cbn [negb andb Z.eqb].
  replace ((g_how g =? LOOK) || (len <? g_size g * 2)) with true
    by (symmetry; apply orb_true_iff; destruct Hsel as [E|E];
        [left; rewrite E; reflexivity| right; apply Z.ltb_lt; exact E]).
  cbv iota.
  apply grm_gbind. eapply implMA_mono; [exact H|]. intros [g1 r1] s' c' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)); [rewrite gret_mret; exact H'| exact H'].
Qed.

(** None in out, eof clear, a gzip member and at least a whole out wanted: gz_decomp straight into the caller's
    buffer; x.have (what it produced) is delivered and cleared; a failure, or nothing more wanted, ends the loop. *)
Lemma grm14_decomp : forall n (g : G) len acc s Q c, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 -> g_eof g = 0 ->
  g_how g = GZIP -> g_size g * 2 <= len ->
  implMA (gz_decomp gops gfuel (set_aout len g) true) s
    (fun r s' c' =>
       if (len - x_have (g_x (fst (fst r))) =? 0) || (snd r =? -1)
       then implMA (mret (set_pos (x_pos (g_x (fst (fst r))) + x_have (g_x (fst (fst r)))) (set_have 0 (fst (fst r))),
                          acc ++ snd (fst r), len - x_have (g_x (fst (fst r))))) s' Q c'
       else implMA (gz_read_loop gops gfuel n
                      (set_pos (x_pos (g_x (fst (fst r))) + x_have (g_x (fst (fst r)))) (set_have 0 (fst (fst r))))
                      (len - x_have (g_x (fst (fst r)))) (acc ++ snd (fst r))) s' Q c') c ->
  implMA (gz_read_loop gops gfuel (S n) g len acc) s Q c.
Proof.
  intros n g len acc s Q c Hl Hh He Hw Hsz H. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh, He, Hw. cbn [negb andb Z.eqb].
  replace ((GZIP =? LOOK) || (len <? g_size g * 2)) with false
    by (symmetry; apply orb_false_iff; split; [reflexivity| apply Z.ltb_ge; exact Hsz]).
  replace (GZIP =? COPY) with false by reflexivity.
  cbv iota.
  apply grm_gbind. eapply implMA_mono; [exact H|]. intros [[g1 got] r1] s' c' H'. cbn [fst snd] in H'.
  cbv beta iota zeta. destruct ((len - x_have (g_x g1) =? 0) || (r1 =? -1)); [rewrite gret_mret; exact H'| exact H'].
Qed.

(** gz_read with len <> 0: the pending skip, then the copy loop (its result [pr_fin14]). *)
Lemma grm14_read : forall (g : G) len s Q c, len <> 0 ->
  implMA (gz_skip_pending gops gfuel g) s
    (fun r s' c' => if snd r =? -1 then implMA (mret (fst r, [])) s' Q c'
                    else implMA (gz_read_loop gops gfuel gfuel (fst r) len []) s'
                           (fun x s'' c'' => implMA (mret (pr_fin14 x)) s'' Q c'') c') c ->
  implMA (gz_read gops gfuel g len) s Q c.
Proof.
  intros g len s Q c Hl H. unfold gz_read.
  replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hl). cbv iota.
  apply grm_gbind. eapply implMA_mono; [exact H|]. intros [g1 r1] s' c' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct (r1 =? -1); [rewrite gret_mret; exact H'|].
  apply grm_gbind. eapply implMA_mono; [exact H'|]. intros [[g2 got] lft] s'' c'' H''.
  cbv beta iota. rewrite gret_mret. unfold pr_fin14 in H''. cbn [fst snd] in H''. exact H''.
Qed.

(** gz_read with len = 0: nothing. *)
Lemma grm14_read0 : forall (g : G) s Q c, implMA (mret (g, [])) s Q c -> implMA (gz_read gops gfuel g 0) s Q c.
Proof. intros g s Q c H. unfold gz_read. replace (0 =? 0) with true by reflexivity. cbv iota. rewrite gret_mret. exact H. Qed.

End Model.

(* ------------------------------------------------------------------------- *)
(* The world inside gz_read's frame                                          *)
(* ------------------------------------------------------------------------- *)

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGz_read = GRDA.
Hypothesis Hpcf : pc_of FGz_fetch = GRDA_FETCH.
Hypothesis Hpce : pc_of FGz_error = GRDA_ERR.
Hypothesis Hpcd : pc_of FGz_decomp = GRDA_DECOMP.
(* 1.4: gz_read's frame is 272 (add sp,sp,-272 at 0xa281c); its gz callees are gz_fetch, gz_error (the end of the
   input in the inlined gz_skip, 0xa2a8c, and in the copy loop, 0xa2f6c) and gz_decomp (the direct arm, 0xa2da4). *)
Hypothesis Hstk : 272 + RT_STACK <= stack_of FGz_read /\ 272 + stack_of FGz_fetch <= stack_of FGz_read
                  /\ 272 + stack_of FGz_error <= stack_of FGz_read /\ 272 + stack_of FGz_decomp <= stack_of FGz_read.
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
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hclaws : client_laws env frame client.
Hypothesis Hcsp : law_client_sp client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hres : (fk_of FGz_fetch <= fk_of FGz_read)%nat /\ (fk_of FGz_error <= fk_of FGz_read)%nat
                  /\ (fk_of FGz_decomp <= fk_of FGz_read)%nat
                  /\ 0 <= cr_of FGz_fetch /\ 0 <= cr_of FGz_error /\ 0 <= cr_of FGz_decomp
                  /\ cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read
                  /\ cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read
                  /\ (lv_of FGz_fetch + lv_of FGz_error + lv_of FGz_error <= lv_of FGz_read)%nat
                  /\ (lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat.
(** The instance laws, as in PGzgetsOkA, and the caller's own memory as client memory ([law_A_client]). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis LAWC : law_A_client addr env client cl_live cl_frames RT.
(** The callees. *)
Hypothesis FETCHAE :
  PGzfetchA.gz_fetch_stmtAE gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis MEMCPYA : ggA_memcpy_fc RT e_asan_memcpy.
Hypothesis ERRA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis DECOMPA :
  gz_decomp_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 5)%nat.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA asegs node nstep obsF).

Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.

(** A model step chosen by a test, as one computation. *)
Lemma grA_if_implMA : forall {T : Type} (b : bool) (x1 x2 : @M St T) s Q c,
  implMA (if b then x1 else x2) s Q c -> if b then implMA x1 s Q c else implMA x2 s Q c.
Proof. intros T b x1 x2 s Q c H. destruct b; exact H. Qed.

(** An interceptor that writes [n] bytes of the caller's own memory at [d] and, elsewhere, only what is not client
    memory: [env] after it, and the write its client footprint (PGzgetsOkA's [gA_env_cpy], here). *)
Lemma grK_env_cpy : forall (Σ' : rts RT) c st (m m' : mem) O sp tp lo d n,
  envA Σ' c st m O sp tp lo -> ART RT Σ' m -> client c st sp d n -> rt_sp0 RT Σ' - STACK_WIN <= lo ->
  lo <= bv_unsigned sp ->
  (forall a : word, aclient (rt_live RT Σ') (rt_frames RT Σ') (bv_unsigned sp) (bv_unsigned a) ->
     ~ (d <= bv_unsigned a < d + n) -> m' a = m a) ->
  wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
  env c st m' O sp tp lo /\ frame c st st m m' sp [(d, d + n)].
Proof.
  intros Σ' c st m m' O sp tp lo d n HE HART Hcl LOW Hlosp PRES WM MI' STK'.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HE as (Henv & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  set (m1 := fun a : word => if (d <=? bv_unsigned a) && (bv_unsigned a <? d + n) then m' a else m a).
  assert (MU1 : munch [(d, d + n)] m m1).
  { intros x Hx. cbn [outside] in Hx. destruct Hx as [Hx _]. unfold m1.
    destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)) eqn:E; [| reflexivity].
    apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia. }
  assert (WM1 : wmono asegs m m1).
  { intros x Hx. unfold m1, wview in *.
    destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)); [| exact Hx].
    specialize (WM x). unfold wview in WM. exact (WM Hx). }
  assert (MI1 : mem_inv asegs m1).
  { intros x. unfold m1, mem_ok_at. destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)).
    - specialize (MI' x). unfold mem_ok_at in MI'. exact MI'.
    - specialize (MI x). unfold mem_ok_at in MI. exact MI. }
  destruct (Lcw c st m m1 O sp tp lo d n Henv Hcl MU1 WM1 MI1) as [Henv1 Hfr1].
  assert (HART1 : ART RT Σ' m1).
  { apply (ART_of_munch RT AF Σ' m m1 _ lo HART LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil].
    intros x Hx. pose proof (LAWC Σ' c st m O sp tp lo d n x HE Hcl Hx) as H.
    exact (ggA_aclient_lower (rt_live RT Σ') (rt_frames RT Σ') (bv_unsigned sp) lo x H Hlosp). }
  assert (HE1 : envA Σ' c st m1 O sp tp lo).
  { split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf| exact Hbd]]]]]. }
  assert (WM2 : wmono asegs m1 m').
  { intros x Hx. unfold m1, wview in *.
    destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)) eqn:E; [exact Hx|].
    specialize (WM x). unfold wview in WM. exact (WM Hx). }
  destruct (HlawA Σ' Σ' c st m1 O sp tp lo st m1 m' O sp HE1 HART1 (Z.le_refl _) HE1 HART1) as [Henv2 Hfr2];
    [| exact WM2| exact MI'| exact STK'|].
  - intros a Ha _ _. unfold m1.
    destruct ((d <=? bv_unsigned a) && (bv_unsigned a <? d + n)) eqn:E; [reflexivity|].
    apply PRES; [exact Ha|]. intros Hin. apply andb_false_iff in E.
    destruct E as [E|E]; [apply Z.leb_gt in E| apply Z.ltb_ge in E]; lia.
  - split; [exact Henv2|].
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono c st st m1 m' sp sp [] [(d, d + n)] Hfr2 ltac:(lia) (fun x _ => I))).
Qed.

(** 1.4: a footprint with or without the buffer, with errno's cell, includes errno's cell. *)
Lemma grK_X_errno_gen : forall (b : bool) (iv : Z * Z) x,
  outside (if b then iv :: ERRNO_IV else ERRNO_IV) x -> outside ERRNO_IV x.
Proof using. intros b [l h] x H. destruct b; [cbn [outside] in H; exact (proj2 H)| exact H]. Qed.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (Bf len0 : Z) (Σ : rts RT) (hb : bool).
Variable R : G * list Z -> St -> mem -> word -> Prop.
Local Notation A := (addr (g_self g0)).
Local Notation usp := (bv_unsigned sp).
(** The caller's footprint: its buffer, when it has one, and errno's cell. *)
Local Notation X := (if hb then (Bf, Bf + len0) :: ERRNO_IV else ERRNO_IV).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g0)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : usp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= usp - stack_of FGz_read.
Hypothesis HfkE : (length (rt_frames RT Σ) + fk_of FGz_read <= FRAMES_MAX)%nat.
Hypothesis HcrE : cr_of FGz_read <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGz_read) <= LIVE_MAX.
Hypothesis Hm0 : g_mode g0 = GZ_READ.
Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlen0 : 0 < len0 < 2 ^ 31.
Hypothesis HBf63 : 0 <= Bf < 2 ^ 63.
(** With a buffer: the caller's, [len0] bytes, addressable, and the position has room for them. *)
Hypothesis HbE : hb = true ->
  0 < Bf /\ Bf + len0 < 2 ^ 63 /\ client c sE sp Bf len0 /\ buf_homeA cl_live c sp Bf len0
  /\ acc asegs mE Bf len0 /\ rng_class RT Σ Bf len0 /\ gz_used g0 + len0 <= POS_MAX.
(** Without one: out is empty. *)
Hypothesis Hh0E : hb = false -> x_have (g_x g0) = 0.

(** gz_read's result at this call, both contracts' at once: [got] in a0, the handle, no more used than delivered;
    with a buffer its bytes there, without one nothing delivered. *)
Definition grR0 (r : G * list Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  a0' = wz (zlen (snd r))
  /\ gzh s' m' A (Some (fst r)) /\ gz_er (Some (fst r)) /\ rd_ok rd_eof (Some (fst r)) s'
  /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g0 + zlen (snd r) /\ zlen (snd r) <= len0
  /\ g_fd (fst r) = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x (fst r))
  /\ (if hb then bytes_at asegs m' Bf (gz_bytes (snd r)) /\ GzReadContracts.rd_arr asegs m' Bf len0
      else snd r = [])
  /\ errno_cellA m'.

(** The contract's result relation is implied by it. *)
Hypothesis HR : forall r s' m' a0', grR0 r s' m' a0' -> R r s' m' a0'.

(** gz_read's contract's post at this call. *)
Definition grQ (r : G * list Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post asegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo X [] (fun r => owned (Some (fst r))) R r s' ms'
                  /\ rt_after_f RT Σ' usp lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGz_read <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGz_read)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some (fst r))).

Lemma grK_facts : 0x7fff7f800000 <= lo /\ lo <= usp - 272 /\ usp + 16 <= USTACK_TOP /\ usp mod 16 = 0
                  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= usp - 272 /\ A + 248 < 2 ^ 47.
Proof.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _). unfold GZ_STATE_SIZE in HAlo.
  split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|]. split; [exact LOW|]. split; ul.
Qed.

Lemma grK_sp' : bv_unsigned (wz (usp + -272)) = usp + -272.
Proof. pose proof grK_facts as (LOS & LO & SPH & _). apply unsigned_lit. unfold USTACK_TOP in SPH. lia. Qed.

(** 1.4: errno's cell at any env of this caller (law_errno_cellA at tp = TP_A). *)
Lemma grK_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof using HenvE law_errno_cellA.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

(** 1.4: a cell at or above lo (gz_read's frame) is outside errno's cell (below lo, errno_cell_lawA). *)
Lemma grK_out_errno : forall y, lo <= y -> outside ERRNO_IV y.
Proof using HenvE law_errno_cellA.
  intros y Hy. pose proof HenvE as (HenvE0 & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [clear - Hy Hlo; lia| exact I].
Qed.

(** 1.4: the caller's buffer is outside errno's cell (a live client chunk is above SEGTOP_A or below
    0x10000, af_live_range; a stack buffer is at or above sp, so above lo). *)
Lemma grK_buf_errno : hb = true -> forall x, Bf <= x < Bf + len0 -> outside ERRNO_IV x.
Proof using HenvE HartE HbE HlenE Hstk AF law_errno_cellA.
  intros Hb x Hx. pose proof HenvE as (HenvE0 & HtpE & _ & HclL & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [| exact I].
  destruct (HbE Hb) as (_ & _ & _ & Hhome & _).
  destruct (Hhome ltac:(clear - Hx; lia)) as [(p & k & Hin & H1 & H2) | Hst].
  - pose proof (af_live_range RT AF Σ mE _ _ HartE (HclL _ Hin)) as (_ & _ & Hr).
    unfold TP_A, SEGTOP_A in *. clear - Hx H1 H2 Hr. lia.
  - pose proof Hstk as (Hs1 & _). unfold RT_STACK in Hs1. clear - Hx Hst Hlo HlenE Hs1. lia.
Qed.

(** 1.4: the caller's footprint includes errno's cell. *)
Lemma grK_X_errno : forall x, outside X x -> outside ERRNO_IV x.
Proof using. intros x H. exact (grK_X_errno_gen hb (Bf, Bf + len0) x H). Qed.

(** In gz_read's body: what the gz layer owns at the frame's sp, the client framed since the entry, the handle,
    the caller's buffer its own (when there is one), the runtime at [Σ'], at most [crs] credits and [lvs] live
    chunks spent, and the live chunks kept. *)
Definition grI (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G) : Prop :=
  envA Σ' c st m (owned (Some g)) (wz (usp + -272)) tp lo
  /\ frame c sE st mE m sp X
  /\ gzh st m A (Some g) /\ gz_er (Some g) /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st
  /\ (hb = true -> client c st sp Bf len0)
  /\ ART RT Σ' m
  /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
  /\ rt_credit RT Σ - crs <= rt_credit RT Σ'
  /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvs)%nat
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some g)).

(** The handle's fd is the entry's, its position no lower. *)
Definition grFrom (g : G) : Prop := g_fd g = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x g).

(** The caller's buffer with [acc] delivered: its first bytes are [acc]'s and the rest is still an array; without
    a buffer, out is empty and nothing is delivered. *)
Definition grBA (m : mem) (g : G) (acc : list Z) : Prop :=
  if hb then exists rest : list byte,
               u8arr asegs m Bf (gz_bytes acc) /\ Z.of_nat (length rest) = len0 - zlen acc
               /\ u8arr asegs m (Bf + zlen acc) rest
  else x_have (g_x g) = 0 /\ acc = [].

(** gz_read's return of [zlen got], after writes [W] inside its frame and what the handle owns (or none): the
    contract's post for the handle [g'] the memory then holds. *)
Lemma grK_exit : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g g' : G) (got : list Z) (W : list (Z * Z)) (P : mem -> Prop) (F : bvmap 5 word) (fc : bv 32)
    (Pm : machine_state -> Prop) (cf : config),
  crs <= cr_of FGz_read -> (lvs <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt asegs (grA_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc (zlen got) W P m)
                         ms) ->
  sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) ->
  (forall m', munch W m m' -> wmono asegs m m' -> ART RT Σ' m') ->
  (forall m', P m' -> munch W m m' -> wmono asegs m m' -> mem_inv asegs m' -> gzh st m' A (Some g')) ->
  gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st -> owned (Some g') = owned (Some g) ->
  gz_used g' <= gz_used g0 + zlen got -> zlen got <= len0 -> grFrom g' ->
  (forall m', munch W m m' -> wmono asegs m m' ->
     if hb then bytes_at asegs m' Bf (gz_bytes got) /\ GzReadContracts.rd_arr asegs m' Bf len0 else got = []) ->
  frm0 fc ->
  implMA (mret (g', got)) st grQ cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g g' got W P F fc Pm cf Hcrs Hlvs Hinv STKf HM' HA Hw Hsub AMW Hgz' Her' Hm' Hrok' Eo
         Hused Hzl [Hfd' Hxp'] Hbuf Hfc.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -272)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite grK_sp'; lia) ltac:(rewrite grK_sp'; exact STKf)) as Henvsp.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' PM' mo' Pm _ cf HM' HA).
  { exact Hw. }
  intros c' HA'. exists Σ'.
  split; [| split; [exact FRS| split; [lia| split; [exact SP0| split; [exact VS0|
    split; [lia| cbn [fst]; rewrite Eo; exact LK]]]]]].
  destruct (asta_unpin RT Σ' PM' mo' _ c' HA') as [HA'' _].
  apply (asta_mono RT Σ' (fun _ => True) _ _ c' (asta_true RT Σ' PM' _ c' HA'')).
  intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST & HP).
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  rewrite <- Eo in Henv1, Hlive, Hbd.
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [cbn [fst]; split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1|
              split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] X Hfr1 ltac:(lia) (fun x _ => I)))|].
    split; [apply keeps_nil|].
    apply HR. unfold grR0. cbn [fst snd].
    split; [reflexivity|]. split; [exact (Hgz' m' HP MU WM MI)|]. split; [exact Her'|]. split; [exact Hrok'|].
    split; [exact Hm'|]. split; [exact Hused|]. split; [exact Hzl|]. split; [exact Hfd'|]. split; [exact Hxp'|].
    split; [exact (Hbuf m' MU WM)| exact (grK_eca _ _ _ _ _ _ Henv1)].
  - cbn [ms_mem]. split; [exact (AMW m' MU WM)| split; [exact MI| exact ST]].
Qed.

(** Writes inside gz_read's frame and what the handle owns (or none), with the runtime state kept: the invariant
    for the new handle. *)
Lemma grK_inv_write : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G) (W : list (Z * Z)),
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp ->
  munch W m m' -> sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) -> wmono asegs m m' -> mem_inv asegs m' ->
  (forall m'', munch W m m'' -> wmono asegs m m'' -> ART RT Σ' m'') ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  owned (Some g') = owned (Some g) ->
  grI crs lvs Σ' st m' g'.
Proof.
  intros crs lvs Σ' st m m' g g' W Hinv STKf MU Hsub WM MI AMW Hgf' Her' Hm' Hrok' Eo.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & _ & _ & _ & _ & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -272)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite grK_sp'; lia) ltac:(rewrite grK_sp'; exact STKf)) as Henvsp.
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  assert (Henv2 : env c st m' (owned (Some g)) (wz (usp + -272)) tp lo).
  { apply (Lpush c st m' m' (owned (Some g)) sp (wz (usp + -272)) tp lo Henv1); [rewrite grK_sp'; lia| | | exact MI].
    - apply munch_refl.
    - apply wmono_refl. }
  rewrite <- Eo in Henv2, Hlive, Hbd, LK.
  refine (conj _ (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] X Hfr1 ltac:(lia) (fun x _ => I)))
            (conj Hgf' (conj Her' (conj Hm' (conj Hrok' (conj Hcl
            (conj (AMW m' MU WM) (conj FRS (conj SP0 (conj VS0 (conj CR (conj LV LK))))))))))))).
  split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf| exact Hbd]]]]].
Qed.

(** The caller's buffer does not meet the state block. *)
Lemma grK_buf_apart : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G),
  hb = true -> grI crs lvs Σ' st m g -> Bf + len0 <= A \/ A + 248 <= Bf.
Proof.
  intros crs lvs Σ' st m g Hb Hinv.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & _ & Hgf & _ & _ & _ & Hcl & _).
  destruct Hgf as [[Hfile _] _].
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ (proj1 Henv) (Hcsp c st sp (wz (usp + -272)) Bf len0 (Hcl Hb)
                                                          ltac:(rewrite grK_sp'; lia))) as Hsep.
  change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hsep.
  rewrite Forall_forall in Hsep. pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as D.
  cbn [fst snd] in D. rewrite <- Hfile in D. unfold GZ_STATE_SIZE in D. exact D.
Qed.

(** The caller's buffer in gz_read's body: accessible and of its class at the current runtime state. *)
Lemma grK_buf : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G),
  hb = true -> grI crs lvs Σ' st m g -> acc asegs m Bf len0 /\ rng_class RT Σ' Bf len0.
Proof.
  intros crs lvs Σ' st m g Hb Hinv.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  destruct Hinv as ((_ & _ & _ & Hcl1 & _ & _) & _ & _ & _ & _ & _ & _ & ART' & _ & SP0 & VS0 & _).
  destruct (HbE Hb) as (_ & _ & _ & HhomeE & HaccE & HrngE & _).
  destruct (HhomeE ltac:(lia)) as [(p & k & Hin & H1 & H2) | Hst].
  - pose proof (Hcl1 _ Hin) as Hin'.
    destruct (af_acc_live RT AF Σ' m p k ART' Hin') as [_ Hacc].
    split; [exact (ggA_acc_sub m p k Bf len0 Hacc H1 H2)|].
    left. exists p, k. split; [exact Hin'| lia].
  - exact (bs_stack_sub RT AF Σ Σ' mE m usp Bf len0 len0 HartE ART' SP0 VS0 ltac:(lia) Hst ltac:(lia) ltac:(lia)
             HaccE HrngE).
Qed.

(** Each byte of the caller's buffer is client memory at the current runtime state, at gz_read's frame sp. *)
Lemma grK_bufcl : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G) x,
  hb = true -> grI crs lvs Σ' st m g -> Bf <= x < Bf + len0 ->
  aclient (rt_live RT Σ') (rt_frames RT Σ') (usp + -272) x.
Proof.
  intros crs lvs Σ' st m g x Hb Hinv Hx.
  destruct Hinv as (Henv & _ & _ & _ & _ & _ & Hcl & _).
  pose proof (Hcsp c st sp (wz (usp + -272)) Bf len0 (Hcl Hb) ltac:(rewrite grK_sp'; lia)) as Hcl'.
  pose proof (LAWC Σ' c st m _ (wz (usp + -272)) tp lo Bf len0 x Henv Hcl' Hx) as H.
  rewrite grK_sp' in H. exact H.
Qed.

(** A stretch that writes nothing: the invariant at the new memory. *)
Lemma grK_inv_same : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G),
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp -> munch [] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  grI crs lvs Σ' st m' g.
Proof.
  intros crs lvs Σ' st m m' g Hinv STKf MU WM MI.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (_ & _ & Hgf & Her & Hm & Hrok & _ & ART' & _ & SP0 & _).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
  { apply (disj_all_keeps asegs [] _ m m' MU WM). unfold disj_all. apply Forall_forall. intros iv _.
    cbv beta. cbn [disjoint_from]. exact I. }
  eapply (grK_inv_write crs lvs Σ' st m m' g g [] Hinv STKf MU);
    [intros x _; exact I| exact WM| exact MI| | | exact Her| exact Hm| exact Hrok| reflexivity].
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' [] lo ART' LOW' MU' WM'). apply wclient_nil.
  - exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** After a callee that framed nothing of the caller's (its [frame] at gz_read's sp with no footprint): the
    caller's frame since the entry, its buffer still its own, and what [grBA] says, for a handle with the same
    x.have. *)
Lemma grK_ba_call : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st st2 : St) (m m2 : mem) (g g2 : G) (acc : list Z),
  grI crs lvs Σ' st m g -> frame c st st2 m m2 (wz (usp + -272)) ERRNO_IV -> x_have (g_x g2) = x_have (g_x g) ->
  grBA m g acc ->
  frame c sE st2 mE m2 sp X /\ (hb = true -> client c st2 sp Bf len0) /\ grBA m2 g2 acc.
Proof.
  intros crs lvs Σ' st st2 m m2 g g2 acc Hinv Hfr2 Eh HBA.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hclaws as (Lcf & Lck & Lcs).
  pose proof Hinv as (_ & Hfr & _ & _ & _ & _ & Hcl & _).
  pose proof (Lmono c st st2 m m2 sp (wz (usp + -272)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite grK_sp'; lia) (fun x H => H)) as Fr0.
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st2 m m2 sp (wz (usp + -272)) ERRNO_IV X Hfr2
                                                  ltac:(rewrite grK_sp'; lia) grK_X_errno))|].
  split; [intros Hb; exact (Lcf c st st2 m m2 sp ERRNO_IV Bf len0 Fr0 (Hcl Hb))|].
  unfold grBA in *. destruct (Bool.bool_dec hb true) as [Hb|Hb].
  - rewrite Hb in HBA |- *. destruct HBA as (rest & Hba & Hrl & Hu).
    assert (KB : forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m2 x = m x)
      by (intros x Hx; exact (Lck c st st2 m m2 sp ERRNO_IV Bf len0 x Fr0 (Hcl Hb) Hx (grK_buf_errno Hb _ Hx))).
    assert (Hz : 0 <= zlen acc) by (unfold zlen; lia).
    exists rest. split; [| split; [exact Hrl|]].
    + apply (grA_u8arr_agree m m2 _ _ Hba). intros x Hx. apply KB. rewrite ggA_len_gz_bytes in Hx. lia.
    + apply (grA_u8arr_agree m m2 _ _ Hu). intros x Hx. apply KB. lia.
  - apply Bool.not_true_is_false in Hb. rewrite Hb in HBA |- *. destruct HBA as [Hh Ha].
    split; [rewrite Eh; exact Hh| exact Ha].
Qed.

(** After writes inside the state block: what [grBA] says (the buffer is apart from the block). *)
Lemma grK_ba_head : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G) (acc : list Z),
  grI crs lvs Σ' st m g -> munch [(A, A + 248)] m m' -> (hb = false -> x_have (g_x g') = 0) ->
  grBA m g acc -> grBA m' g' acc.
Proof.
  intros crs lvs Σ' st m m' g g' acc Hinv MU Hh' HBA.
  unfold grBA in *. destruct (Bool.bool_dec hb true) as [Hb|Hb].
  - pose proof (grK_buf_apart crs lvs Σ' st m g Hb Hinv) as DA.
    rewrite Hb in HBA |- *. destruct HBA as (rest & Hba & Hrl & Hu).
    assert (Hz : 0 <= zlen acc) by (unfold zlen; lia).
    exists rest. split; [| split; [exact Hrl|]].
    + apply (grA_u8arr_agree m m' _ _ Hba). intros x Hx. apply MU. cbn [outside]. split; [| exact I].
      rewrite ggA_len_gz_bytes in Hx. lia.
    + apply (grA_u8arr_agree m m' _ _ Hu). intros x Hx. apply MU. cbn [outside]. split; [| exact I]. lia.
  - apply Bool.not_true_is_false in Hb. rewrite Hb in HBA |- *. destruct HBA as [_ Ha].
    split; [exact (Hh' Hb)| exact Ha].
Qed.

(** gz_fetch(state) from gz_read's frame, out empty: by [PGzfetchA.gz_fetch_stmtAE] (its full budget, which must
    be left); its post with the budget counted from gz_read's entry. *)
Lemma grK_fcall : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G)
    (ra' t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config) (Q : G * Z -> St -> config -> Prop),
  crs + cr_of FGz_fetch <= cr_of FGz_read -> (lvs + lv_of FGz_fetch <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> mat_stable PM' -> fdfs_only PM' -> x_have (g_x g) = 0 -> frm0 fc ->
  ASTA RT Σ' (pin PM' mo')
    (eq (entry_st ra' (wz (usp + -272)) gp tp t0 t1 t2 y0 y1 (wz A) a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11
                  t3 t4 t5 t6 F fc GRDA_FETCH m)) cf ->
  (forall r st2 cf2 (Σ2 : rts RT),
     ASTA RT Σ2 (fun _ => True)
       (fun ms' => gz_post asegs (envA Σ2) frame ra' (wz (usp + -272)) gp tp y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11
                     c st m lo ERRNO_IV [] (fun r0 : G * Z => owned (Some (fst r0)))
                     (fun r0 s' m' a0' =>
                        GzReadContracts.rd_pos asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g A
                          r0 s' m' a0'
                        /\ (snd r0 = 0 -> g_eof (fst r0) = 1) /\ errno_cellA m')
                     r st2 ms'
                   /\ rt_after_f RT Σ2 (bv_unsigned (wz (usp + -272))) lo m (ms_mem ms')) cf2 ->
     rt_frames RT Σ2 = rt_frames RT Σ -> rt_credit RT Σ - (crs + cr_of FGz_fetch) <= rt_credit RT Σ2 ->
     rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
     (length (rt_live RT Σ2) <= length (rt_live RT Σ) + (lvs + lv_of FGz_fetch))%nat ->
     live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned (Some g0)) (owned (Some (fst r))) ->
     Q r st2 cf2) ->
  implMA (gz_fetch gops gfuel g) st Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g ra' t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6
         F fc cf Q Hb1 Hb2 Hinv HM' HFD Hh Hfc HA HQ.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hstk as (_ & Hs3 & _).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (CALL : call_ok RT Σ' m (wz (usp + -272)) lo).
  { unfold call_ok. rewrite grK_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
    clear - USP16. Z.div_mod_to_equations. lia. }
  assert (PRE : GzReadContracts.rd_live asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g A st m
                  (wz A)).
  { split; [split; [exact Hgf| reflexivity]|]. split; [exact Hm|]. split; [exact Her| exact Hrok]. }
  pose proof (FETCHAE g A Hh) as FC. unfold call_contract_A in FC. rewrite Hpcf in FC.
  eapply implMA_mono.
  { eapply FC.
    - exact Henv.
    - exact (conj PRE (grK_eca _ _ _ _ _ _ Henv0)).
    - constructor.
    - rewrite grK_sp'. lia.
    - rewrite grK_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - exact CALL.
    - rewrite grK_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA. }
  intros r st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
  apply (HQ r st2 cf2 Σ2 HC); [rewrite FRS2; exact FRS| lia| rewrite SP2; exact SP0| rewrite VS2; exact VS0| lia|].
  exact (live_keep_trans _ _ _ _ _ _ _ LK LK2).
Qed.

(** The handle's head as the walks take it ([gunA_hd]: junk and again as word cells), and the rest of the relation
    (PGzgetsOkA's [gA_rel], here). *)
Lemma grK_rel : forall (st : St) (m : mem) (g : G), gzh st m A (Some g) -> g_mode g = GZ_READ ->
  exists nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
    rw_cells asegs m A
      (gunA_hd (x_have (g_x g)) nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
               inp outp (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g) (g_strategy g) rst skip
               (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
    /\ rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt start skip ni no how eof past rst ao
    /\ gz_mem asegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ (16 <= length pad0)%nat
    /\ how = g_how g /\ eof = g_eof g /\ past = g_past g /\ skip = g_skip g.
Proof.
  intros st m g [[Hfile Hrel] Hok] Hm. destruct (Hok g eq_refl) as (Hgok & _ & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Eskip & _). destruct (Hfrd Hm) as (_ & Ehw & Eef & Eps).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split.
  { pose proof (PGzlookA.glk_hd_ofA g m A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
    rewrite Hm in GH. unfold gunA_hd. unfold RLook.glk_hd in GH. exact GH. }
  split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|].
  split; [exact Hz|]. split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|].
  split; [exact Hgok|]. split; [eapply GzHead14.head_cells_pad0_len; exact Hhead|].
  split; [exact Ehw|]. split; [exact Eef|]. split; [exact Eps| exact Eskip].
Qed.

(** After stores inside the head ([(A, A + 136)]): the invariant for a handle [g'] that differs from [g] only in
    fields the head holds, given the new head cells (as the walks leave them) and [g']'s field facts
    (PGzgetsOkA's [gA_head_move], here). *)
Lemma grK_head_move : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G)
    nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1 p2,
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp ->
  rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat ->
  munch [(A, A + 136)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' A
    (gunA_hd (x_have (g_x g')) nxt' (x_pos (g_x g')) GZ_READ (g_fd g') (addr (fst (g_path g'))) (g_size g') (g_want g')
             inp outp (g_direct g') (g_junk g') how (g_again g') start eof past' (g_level g') (g_strategy g') rst skip'
             (g_err g') (msg_addr addr g') (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  gz_fields addr g' inp outp nxt' start skip' ni no how eof past' rst ao ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g -> g_strm g' = g_strm g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> g_msg g' = g_msg g ->
  gz_live g' = gz_live g -> g_fd g' = g_fd g -> owned (Some g') = owned (Some g) ->
  gz_ok g' -> gz_er (Some g') ->
  grI crs lvs Σ' st m' g'.
Proof.
  intros crs lvs Σ' st m m' g g' nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1
         p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU WM MI GH' Hf' Eself Ein Eout Epath Estrm Esize Emode
         Edir Emsg Elive Efd Eo Hok' Her'.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (Hm' : g_mode g' = GZ_READ) by (rewrite Emode; exact Hm).
  pose proof Hgf as [_ Hokg]. destruct (Hokg g eq_refl) as (_ & HA' & HA63).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  eapply (grK_inv_write crs lvs Σ' st m m' g g' [(A, A + 136)] Hinv STKf MU).
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I].
  - exact WM.
  - exact MI.
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
    split; [exact INA| lia].
  - split; [split; [rewrite Eself; exact Hfile|]|].
    + assert (Kt : keeps asegs (GzKeepA.tail_K addr dblocks iblocks g') m m').
      { apply (disj_all_keeps asegs _ _ m m' MU WM). unfold disj_all, GzKeepA.tail_K. constructor.
        - cbn. rewrite Eself, <- Hfile. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
        - apply Forall_forall. intros iv Hiv.
          assert (Hiv' : In iv (fp_of addr (gz_owned dblocks iblocks g))).
          { pose proof Eo as Eo'. unfold GzContracts.owned, gz_allocs in Eo'. injection Eo' as _ Eo'.
            rewrite <- Eo'. exact Hiv. }
          pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
          destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv'). cbn.
          rewrite <- Hfile in Hd. unfold GZ_STATE_SIZE in Hd. split; [lia| exact I]. }
      assert (GH'' : rw_cells asegs m' (addr (g_self g))
                       (head_cells addr g' nxt' inp outp start skip' how eof past' rst pad0 pad1)).
      { unfold head_cells. rewrite <- Hfile. apply PGzlookA.glk_hd_toA; [exact Hm'| exact L16|].
        rewrite Hm'. unfold gunA_hd in GH'. unfold RLook.glk_hd. exact GH'. }
      rewrite Hfile in Hzs, Hz |- *.
      exact (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m' g g' nxt' inp outp start
               skip' ni no ti to how eof past' rst ao pad0 pad1 p1 p2 Hzs Hmem Hz Hdisj Hrng
               (proj1 (pf_api_read g Her Hm g eq_refl)) Eself Ein Eout Epath Estrm Esize Emode Edir Elive
               (or_intror Emsg) Kt GH'' Hf').
    + intros g1 E. injection E as <-. split; [exact Hok'|]. split; [exact HA'| exact HA63].
  - exact Her'.
  - exact Hm'.
  - exact (sk_rd_same rd_eof g g' st Hrok Efd Emode).
  - exact Eo.
Qed.

(** After the direct arm's two stores inside the stream's public part (avail_out := [k], next_out := [bp]), the
    head as it was: the invariant for [set_aout k g] (by [GzRFrame.gz_rel_hz], as PGzfetchA's GZIP arm). *)
Lemma grK_zs_move : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G) (k bp : Z)
    nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat -> 0 <= k < 2 ^ 32 ->
  munch [(A + 136, A + 184)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' A
    (gunA_hd (x_have (g_x g)) nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
             inp outp (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g) (g_strategy g) rst skip
             (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  rw_cells asegs m' (A + GZ_OFF_STRM) (zs_head ni 0 ti bp k to p1 p2) ->
  grI crs lvs Σ' st m' (set_aout k g).
Proof.
  intros crs lvs Σ' st m m' g k bp nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hinv STKf Hfields Hmem Hz Hdisj Hrng Hfile L16 Hk MU WM MI GH' ZS'.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof Hgf as [_ Hokg]. destruct (Hokg g eq_refl) as (Hgok & HA' & HA63).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  assert (Hm' : g_mode (set_aout k g) = GZ_READ) by exact Hm.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  eapply (grK_inv_write crs lvs Σ' st m m' g (set_aout k g) [(A + 136, A + 184)] Hinv STKf MU).
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I].
  - exact WM.
  - exact MI.
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
    split; [exact INA| lia].
  - split; [split; [exact Hfile|]|].
    + assert (GH'' : rw_cells asegs m' (addr (g_self g))
                       (head_cells addr (set_aout k g) nxt inp outp start skip how eof past rst pad0 pad1)).
      { unfold head_cells. rewrite <- Hfile. apply PGzlookA.glk_hd_toA; [exact Hm'| exact L16|].
        rewrite Hm'. unfold gunA_hd in GH'. unfold RLook.glk_hd. exact GH'. }
      rewrite Hfile in Hz, ZS' |- *.
      refine (gz_rel_hz asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                (KitAW.zrd_frame_of_keep addr zrd dblocks Hzrd) (KitAW.zri_frame_of_keep addr zri iblocks Hzri)
                m m' g (set_aout k g) nxt inp outp start skip ni ni bp ti to how eof past rst k pad0 pad1 p1 p2
                nxt start skip no how eof past rst ao Hfields Hmem Hz Hdisj Hrng _ WM GH'' _ _ Eain
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      * eapply munch_weaken; [| exact MU]. intros x Hx. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx.
        cbn [outside] in Hx |- *. destruct Hx as [Hx _]. rewrite <- Hfile in Hx. split; [lia| exact I].
      * change (s_ain (g_strm (set_aout k g))) with (s_ain (g_strm g)). rewrite Eain. exact ZS'.
      * exact (grA_aout_fields addr g k inp outp nxt start skip ni no how eof past rst ao bp k Hfields Hm).
    + intros g1 E. injection E as <-. split; [exact (grA_aout_ok g k Hgok Hm Hk)|]. split; [exact HA'| exact HA63].
  - exact (grA_aout_er g k Her).
  - exact Hm'.
  - exact (sk_rd_same rd_eof g (set_aout k g) st Hrok eq_refl eq_refl).
  - reflexivity.
Qed.

(** After an interceptor that wrote [n] bytes of the caller's buffer at [d] ([rt_after], and its [rt_pres_ex] at
    gz_read's frame): the invariant. *)
Lemma grK_rt_keep : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G) (d n : Z),
  hb = true -> grI crs lvs Σ' st m g -> Bf <= d -> d + n <= Bf + len0 ->
  (forall a : word, aclient (rt_live RT Σ') (rt_frames RT Σ') (usp + -272) (bv_unsigned a) -> ~ (d <= bv_unsigned a < d + n) ->
     m' a = m a) ->
  rt_after RT Σ' (usp + -272) lo m m' ->
  grI crs lvs Σ' st m' g.
Proof.
  intros crs lvs Σ' st m m' g d n Hb Hinv Hd Hn PRES (ART2 & MI2 & WM2 & STK2).
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (Hcsp c st sp (wz (usp + -272)) Bf len0 (Hcl Hb) ltac:(rewrite grK_sp'; lia)) as Hcl'.
  destruct (grK_env_cpy Σ' c st m m' (owned (Some g)) (wz (usp + -272)) tp lo Bf len0 Henv ART' Hcl' LOW'
              ltac:(rewrite grK_sp'; lia)) as [Henv2 Hfr2].
  { intros a Ha Hout. rewrite grK_sp' in Ha. apply PRES; [exact Ha| lia]. }
  { exact WM2. }
  { exact MI2. }
  { rewrite grK_sp'. exact STK2. }
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ Henv0 Hcl') as Hsep.
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
  { intros x Hx. split; [| apply WM2].
    destruct (ggA_not_outside (fp_of addr (owned (Some g))) (bv_unsigned x) Hx) as (lo1 & hi1 & Hin & H1 & H2).
    apply PRES.
    - right; right; left. unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p k] & Ep & Hin).
      injection Ep as <- <-. rewrite Forall_forall in Hlive. exists (addr p), k. split; [exact (Hlive _ Hin)| lia].
    - rewrite Forall_forall in Hsep. pose proof (Hsep _ Hin) as D. cbn [fst snd] in D. lia. }
  assert (EX : X = (Bf, Bf + len0) :: ERRNO_IV) by (rewrite Hb; reflexivity).
  refine (conj _ (conj _ (conj _ (conj Her (conj Hm (conj Hrok (conj Hcl (conj ART2 (conj FRS (conj SP0 (conj VS0
            (conj CR (conj LV LK))))))))))))).
  - split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf| exact Hbd]]]]].
  - rewrite EX in Hfr |- *.
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (usp + -272)) [(Bf, Bf + len0)] ((Bf, Bf + len0) :: ERRNO_IV)
                                           Hfr2 ltac:(rewrite grK_sp'; lia) (fun x H => conj (proj1 H) I))).
  - exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** The copy loop's register file (PGz_readAW2's [grA_mr]). *)
Local Notation gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got :=
  (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) (wz 4294967295) a0 a1 a2 a3 a4 a5 a6 a7
       x2 (wz bp) x4 (wz left) (wz (A ≫ 3 + SHB)) (wz (A + 16)) (wz got) x9 (wz SHB) (wz (A + 28)) t3 t4 t5 t6).
Local Notation frM := (grA_frM A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

(** __asan_memcpy(buf + got, x.next, k) from the copy loop, by the runtime's contract: [k] more bytes of out in the
    caller's buffer, the state block and the frame as they were. *)
Lemma grK_cpy : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G)
    (acc : list Z) (rest : list byte) (w : list Z) (k nxt left op osz : Z) (j0 j8 : list byte)
    (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (u0 u1 u2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config)
    {T : Type} (act : @M St T) (Q : T -> St -> config -> Prop),
  hb = true -> grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR (wz GRDA_RC) u0 u1 u2 (wz (Bf + zlen acc)) (wz nxt) (wz k) b3 b4 b5 b6 b7 (wz left) (wz k) (wz k)
                 u3 u4 u5 u6 (Bf + zlen acc) left (zlen acc))
             F (wz e_asan_memcpy) fc None m (seg_rom asegs))) cf ->
  0 < k -> zlen acc + k <= len0 -> zlen w = k ->
  u8arr asegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr asegs m (Bf + zlen acc) rest ->
  bytes_at asegs m nxt (gz_bytes w) ->
  In (op, osz) (rt_live RT Σ') -> op <= nxt -> nxt + k <= op + osz -> op + osz <= lo -> 0 < op ->
  (Bf + len0 <= op \/ op + osz <= Bf) ->
  (forall (m'' : mem) (u0' u1' u2' a1' a2' a3' a4' a5' a6' a7' u3' u4' u5' u6' : word) (F' : bvmap 5 word) (c'' : config),
     grI crs lvs Σ' st m'' g -> (forall x : word, A <= bv_unsigned x < A + 248 -> m'' x = m x) ->
     rw_cells asegs m'' (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
     u8arr asegs m'' Bf (gz_bytes (acc ++ w)) -> u8arr asegs m'' (Bf + zlen (acc ++ w)) (skipn (Z.to_nat k) rest) ->
     ASTA RT Σ' (pin PM' mo')
       (eq (MS (gMR (wz GRDA_RC) u0' u1' u2' (wz (Bf + zlen acc)) a1' a2' a3' a4' a5' a6' a7' (wz left) (wz k) (wz k)
                    u3' u4' u5' u6' (Bf + zlen acc) left (zlen acc))
                F' (wz GRDA_RC) fc None m'' (seg_rom asegs))) c'' ->
     implMA act st Q c'') ->
  implMA act st Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g acc rest w k nxt left op osz j0 j8 w16 w24 w32 w40 w48 j56 u0 u1 u2 b3 b4 b5 b6 b7
         u3 u4 u5 u6 F fc cf T act Q
         Hb Hinv FR HM' HFD HA Hk Hkl Hw Hba Hrl Hu Hbw Hin Hop1 Hop2 Hop3 Hop0 Hsepo HK.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hclaws as (Lcf & Lck & Lcs).
  pose proof HenvE as (HenvE0 & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frM in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -272)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite grK_sp'; lia) ltac:(rewrite grK_sp'; exact STKf)) as Henvsp.
  pose proof (Lcs _ _ _ _ _ _ _ _ _ Henvsp (Hcl Hb)) as Hbfs.
  destruct (HbE Hb) as (HBf0 & HBfh & HclE & HhomeE & HaccE & HrngE & HU).
  pose proof (rng_top RT AF Σ mE Bf len0 HartE HrngE) as (_ & HBtop). unfold USTACK_TOP in HBtop.
  assert (Hz : 0 <= zlen acc) by (unfold zlen; lia).
  destruct (grK_buf crs lvs Σ' st m g Hb Hinv) as [Hbacc Hbrng].
  destruct (af_acc_live RT AF Σ' m op osz ART' Hin) as [_ Hoacc].
  destruct (asta_unpin RT Σ' PM' mo' _ cf HA) as [_ Ho].
  assert (Elen : Z.of_nat (length (gz_bytes w)) = k) by (rewrite ggA_len_gz_bytes; exact Hw).
  assert (Hwr : wr_at asegs m (Bf + zlen acc) k).
  { destruct Hu as [_ Hwu]. destruct (pr_wr_at_splitA m _ _ k Hwu ltac:(lia)) as [Hw1 _]. exact Hw1. }
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PM' mo' cf HA); [| exact Ho].
  eapply cps_conseq.
  { refine (MEMCPYA Σ' (pin PM' mo') (wz GRDA_RC) (wz (usp + -272)) gp tp u0 u1 u2 (wz A) (wz 4294967295)
              (wz (Bf + zlen acc)) (wz nxt) (wz k) b3 b4 b5 b6 b7 (wz left) (wz (Bf + zlen acc)) (wz k) (wz left)
              (wz (A ≫ 3 + SHB)) (wz (A + 16)) (wz (zlen acc)) (wz k) (wz SHB) (wz (A + 28))
              u3 u4 u5 u6 F fc m
              (Bf + zlen acc) nxt (gz_bytes w) lo
              (pin_fdfs_only PM' mo' HFD) (pin_mat_stable PM' mo' HM') eq_refl eq_refl _ _ _ _ Hbw _ _ _ ART' MI _).
    - rewrite Elen. reflexivity.
    - unfold USTACK_TOP in *; lia.
    - unfold USTACK_TOP in *; lia.
    - unfold USTACK_TOP in *; lia.
    - rewrite Elen. split.
      + intros _. split; [exact (ggA_acc_sub m op osz nxt k Hoacc Hop1 Hop2)|].
        left. exists op, osz. split; [exact Hin| lia].
      + left. lia.
    - rewrite Elen. split; [| split].
      + intros _. split; [exact (ggA_acc_sub m Bf len0 (Bf + zlen acc) k Hbacc ltac:(lia) ltac:(lia))|].
        exact (ggA_rng_sub RT Σ' Bf len0 (Bf + zlen acc) k Hbrng ltac:(lia) ltac:(lia)).
      + intros i Hi. rewrite grK_sp'. exact (grK_bufcl crs lvs Σ' st m g (Bf + zlen acc + i) Hb Hinv ltac:(lia)).
      + exact Hwr.
    - rewrite Elen. lia.
    - unfold call_ok. rewrite grK_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia. }
  { intros c0 H0. exact H0. }
  intros c' Hpost. exists Σ'. eexists. split; [exact Hpost|].
  destruct (ASTA_unpack RT Σ' _ _ c' Hpost) as (ms6 & (m6 & (v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 &
                                                            v5 & v6 & F6 & ->) & RTA & PRES & BZ) & HA6).
  rewrite ret_pc_even in HA6 by (unfold GRDA_RC; lia).
  rewrite grK_sp' in RTA, PRES. rewrite Elen in PRES.
  pose proof RTA as (ART6 & MI6 & WM6 & STK6).
  pose proof (grK_rt_keep crs lvs Σ' st m m6 g (Bf + zlen acc) k Hb Hinv ltac:(lia) ltac:(lia) PRES RTA) as Hinv6.
  assert (FR6 : rw_cells asegs m6 (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56)).
  { apply (rw_cells_agree_nw asegs m m6 _ _ FR). intros yq Hyq. unfold grA_frM in Hyq.
    cbn [app cells_size csize Nat.add] in Hyq. apply PRES; [left; unfold USTACK_TOP in *; lia| lia]. }
  assert (Hb6 : u8arr asegs m6 Bf (gz_bytes acc)).
  { apply (grA_u8arr_agree m m6 _ _ Hba). intros x Hx. rewrite ggA_len_gz_bytes in Hx.
    apply PRES; [exact (grK_bufcl crs lvs Σ' st m g (bv_unsigned x) Hb Hinv ltac:(lia))| lia]. }
  assert (Hw6 : u8arr asegs m6 (Bf + zlen acc) (gz_bytes w)).
  { split; [exact BZ| rewrite Elen; exact (wr_at_transport asegs m m6 _ _ Hwr WM6)]. }
  destruct (pr_u8arr_splitA m (Bf + zlen acc) rest k Hu ltac:(lia)) as [_ Hrest].
  assert (Hrest6 : u8arr asegs m6 (Bf + zlen acc + k) (skipn (Z.to_nat k) rest)).
  { apply (grA_u8arr_agree m m6 _ _ Hrest). intros x Hx. rewrite length_skipn in Hx.
    apply PRES; [exact (grK_bufcl crs lvs Σ' st m g (bv_unsigned x) Hb Hinv ltac:(lia))| lia]. }
  assert (KA : forall x : word, A <= bv_unsigned x < A + 248 -> m6 x = m x).
  { pose proof Hgf as Hgf'. destruct Hgf' as [[Hfile _] _].
    pose proof (grK_buf_apart crs lvs Σ' st m g Hb Hinv) as DA.
    intros x Hx. apply PRES; [| lia]. right; right; left. exists A, 248. split; [| lia].
    inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  apply (HK m6 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 F6 _ Hinv6 KA FR6).
  - rewrite ggA_gz_bytes_app. apply ggA_u8arr_app; [exact Hb6| rewrite ggA_len_gz_bytes; exact Hw6].
  - replace (Bf + zlen (acc ++ w)) with (Bf + zlen acc + k) by (unfold zlen in *; rewrite length_app; lia).
    exact Hrest6.
  - exact HA6.
Qed.

(** "unexpected end of file" (0x23e60): a literal the runtime keeps addressable (its ACC_LITS row), with one 0 byte
    of rodata after its NUL up to the next 8-aligned address (as PGzgetsOkA's). *)
Lemma grK_elit : ro_litA RT GRDA_EMSG (zlen msg_unexpected_eof + 1).
Proof.
  assert (E : zlen msg_unexpected_eof + 1 = 23) by reflexivity. rewrite E.
  unfold ro_litA, GRDA_EMSG. split; [lia|]. split; [unfold SEGTOP_A; lia|].
  intros Σ0 m0 Hart0. pose proof (af_acc_lits RT AF Σ0 m0 Hart0) as H. rewrite Forall_forall in H.
  apply (H (0x23e40, 23)). unfold ACC_LITS. repeat (first [left; reflexivity | right]).
Qed.

Lemma grK_emsg_ro : ro_bytes asegs GRDA_EMSG (gz_bytes (msg_unexpected_eof ++ [0])).
Proof. unfold GRDA_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma grK_emsg_slack : ro_bytes asegs (GRDA_EMSG + zlen msg_unexpected_eof + 1) (gz_bytes [0]).
Proof. unfold GRDA_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma grK_emsg_cstr : forall m, mem_inv asegs m -> GzContracts.cstr asegs m GRDA_EMSG msg_unexpected_eof.
Proof.
  intros m Hmi. split.
  - unfold GRDA_EMSG. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold msg_unexpected_eof. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") from gz_read's frame ([ra'] its return address), out
    empty, by its contract: the handle after it ([PDecomp.pd_ge g 0 e' mg]: an error set, the rest as it was), the
    invariant with gz_error's budget spent, the memory above the frame's sp as it was. *)
Lemma grK_err : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (ra' : Z)
    (t0 t1 t2 y0 y1 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config) (K : G -> St -> config -> Prop),
  crs + cr_of FGz_error <= cr_of FGz_read -> (lvs + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> grBA m g acc -> mat_stable PM' -> fdfs_only PM' -> frm0 fc ->
  x_have (g_x g) = 0 -> g_eof g = 1 -> g_how g = GZIP ->
  0 <= ra' < 2 ^ 64 -> ra' mod 2 = 0 ->
  ASTA RT Σ' (pin PM' mo')
    (eq (entry_st (wz ra') (wz (usp + -272)) gp tp t0 t1 t2 y0 y1 (wz A) (wz (-5)) (wz GRDA_EMSG) a3 a4 a5 a6 a7
                  y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 F fc GRDA_ERR m)) cf ->
  (forall (e' : Z) (mg : option (ptr * list Z)) (st2 : St) (m2 : mem) (Σ2 : rts RT) (F2 : bvmap 5 word)
          (fc2 : bv 32) (cf2 : config) (v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 : word),
     (e' = Z_BUF_ERROR \/ e' = Z_MEM_ERROR) ->
     grI (crs + cr_of FGz_error) (lvs + lv_of FGz_error) Σ2 st2 m2 (PDecomp.pd_ge g 0 e' mg) ->
     grBA m2 (PDecomp.pd_ge g 0 e' mg) acc ->
     (forall yq : word, usp + -272 <= bv_unsigned yq -> m2 yq = m yq) ->
     frm0 fc2 -> stk asegs m2 lo (usp + -272) -> mem_inv asegs m2 ->
     ASTA RT Σ2 (pin (fun _ => True) (cfg_model cf2))
       (eq (MS (mkR (wz ra') (wz (usp + -272)) gp tp v0 v1 v2 y0 y1 e0 e1 e2 e3 e4 e5 e6 e7 y2 y3 y4 y5 y6 y7 y8 y9
                    y10 y11 v3 v4 v5 v6) F2 (wz ra') fc2 None m2 (seg_rom asegs))) cf2 ->
     K (PDecomp.pd_ge g 0 e' mg) st2 cf2) ->
  implMA (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st K cf.
Proof.
  intros crs lvs Σ' PM' mo' g st m acc ra' t0 t1 t2 y0 y1 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6
         F fc cf K Hbc Hbl Hinv HBA HM' HFD Hfc Eh0 Heof1 Ehg Hra Hra2 HA HK.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof.
  pose proof Hgf as [_ Hok]. destruct (Hok g eq_refl) as (_ & HA' & HA63).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  assert (Hs : g_size g <> 0).
  { destruct Ehow as [E|(_ & _ & Sz)]; [| exact Sz]. rewrite Ehg in E. unfold GZIP, LOOK in E. clear - E. lia. }
  destruct (F1 Hs) as (pi & Epi & Einp).
  destruct (F2 (conj Hs (or_introl Hm))) as (po' & Epo' & Eoutp).
  destruct (Hz1 Hs) as (iz & Ezi).
  pose proof Hmem as (_ & Hou & _ & Hpath & _).
  pose proof (PDecomp.pd_own_err_perm dblocks iblocks g Hs) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (PDecomp.pd_own_err dblocks iblocks g)).
  { unfold PDecomp.pd_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (PDecomp.pd_own_err_sep addr dblocks iblocks g Hs Hdisj) as HOdisj.
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R1. rewrite Forall_forall in R1.
    pose proof (R1 _ (in_gzfp_owned addr dblocks iblocks g _ (in_fp addr _ _ (in_owned_msg dblocks iblocks g p bs E))))
      as R2.
    cbn [fst snd] in R2. unfold zlen in R2. clear - R2. lia. }
  assert (Hlen9 : (length (PDecomp.pd_own_err dblocks iblocks g) <= 9)%nat).
  { unfold PDecomp.pd_own_err, buf_allocs, z_allocs. rewrite Epi, Epo', Ezi. cbn [app length].
    pose proof (Hiblen iz) as Hib. clear - Hib. lia. }
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off)
    by (intros N; exfalso; exact (N Eain)).
  pose proof (ERRA g Z_BUF_ERROR (Some msg_unexpected_eof) GRDA_EMSG (PDecomp.pd_own_err dblocks iblocks g)
                nxt inp outp start skip (g_how g) (g_eof g) past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Ok18
                ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Ok25 Hpin Hlen9 HOdisj Hmok Hmr)
    as EC.
  cbv zeta in EC. unfold call_contract_A in EC. rewrite <- Hfile in EC. rewrite Hpce in EC.
  assert (Hhead : rw_cells asegs m A
                    (head_cells addr g nxt inp outp start skip (g_how g) (g_eof g) past rst pad0 pad1)).
  { unfold head_cells. apply PGzlookA.glk_hd_toA; [exact Hm| exact L16|].
    rewrite Hm. unfold RLook.glk_hd. unfold gunA_hd in GH. exact GH. }
  eapply implMA_mono.
  { eapply EC.
    - assert (LB1 : (length (rt_live RT Σ') <= length (cl_live c)
                       + length ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ PDecomp.pd_own_err dblocks iblocks g))%nat)
        by (rewrite <- (Permutation_length HOperm); exact Hbd).
      exact (conj (Lperm _ _ _ _ _ _ _ _ HOperm Henv0) (conj Htp (conj (Permutation_Forall HOperm Hlive)
               (conj Hcl1 (conj Hcf LB1))))).
    - cbv beta iota. split; [exact Hhead|]. split; [exact (conj (proj1 Hpath) Ok24)|].
      split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact (grK_emsg_cstr m MI)|]. split; [exact grK_emsg_ro|].
      split; [vm_compute; intros Hc0'; discriminate Hc0'|]. split; [reflexivity|].
      split; [unfold GRDA_EMSG; lia|].
      split; [change (zlen msg_unexpected_eof) with 22; unfold GRDA_EMSG, SEGTOP_A; lia|].
      split; [intros _; exact grK_elit|].
      intros _. exists (gz_bytes [0]). split; [exact grK_emsg_slack|].
      split; vm_compute; intros Hc0'; discriminate Hc0'.
    - constructor.
    - rewrite grK_sp'. pose proof Hstk as (_ & _ & Hs4 & _). lia.
    - rewrite grK_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - unfold call_ok. rewrite grK_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite grK_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA. }
  intros g2 st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta in LK2.
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fcc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as (Herr' & Hmo' & _ & GH2 & Hmsg2).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite grK_sp' in STK2.
  rewrite (ret_pc_even ra' Hra Hra2) in HC'.
  destruct Herr' as (h & e' & mg & -> & He' & Hh').
  change (set_msg mg (set_err e' (set_have h g))) with (PDecomp.pd_ge g h e' mg) in *.
  assert (Eh : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Eh0]).
  (* what gz_error kept *)
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (PDecomp.pd_own_err dblocks iblocks g)))
    by (left; reflexivity).
  assert (KPe : keeps asegs (PDecomp.pd_kept addr dblocks iblocks g) m m2).
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. rewrite <- Hfile. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold PDecomp.pd_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (PDecomp.pd_own_err dblocks iblocks g)).
  { unfold PDecomp.pd_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left.
    reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr asegs m2 outp (gz_bytes (b_data (g_out g)))).
  { specialize (Hou (conj Hs (or_introl Hm))).
    apply (GzCall.u8arr_agree asegs m m2 _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells asegs m2 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { rewrite <- Hfile. eapply PGzavailA.gav_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  rewrite Hfile in Hz.
  pose proof (PDecomp.pd_ge_perm dblocks iblocks g h e' mg Hs) as P2.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  assert (Henv3 : envA Σ2 c st2 m2 (owned (Some (PDecomp.pd_ge g h e' mg))) (wz (usp + -272)) tp lo).
  { assert (LB2 : (length (rt_live RT Σ2) <= length (cl_live c)
                     + length (owned (Some (PDecomp.pd_ge g h e' mg))))%nat)
      by (rewrite <- (Permutation_length P2); exact Hbd2).
    exact (conj (Lperm _ _ _ _ _ _ _ _ P2 Henv2a) (conj Htp2 (conj (Permutation_Forall P2 Hlive2)
             (conj Hcl2 (conj Hcf2 LB2))))). }
  assert (Hrel2 : gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g))
                    (PDecomp.pd_ge g h e' mg)).
  { refine (PGzdecompA.gdA_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m2 g h e' mg nxt
              inp outp start skip ni no ti to (g_how g) (g_eof g) past rst ao pad0 pad1 p1 p2 Hh' Hfields Hmem Hz Hdisj
              Hrng ZP2 Hm Hs Hsrc KPe U2 _ _).
    - rewrite <- Hfile. exact GH2.
    - intros p bs Em. rewrite <- Hfile. exact (Hmsg2 p bs Em). }
  assert (Hgf2 : gzh st2 m2 A (Some (PDecomp.pd_ge g h e' mg))).
  { split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|]. intros g1 E. injection E as <-.
    split; [| split; [exact HA'| exact HA63]].
    apply PDecomp.pd_ge_ok; [exact Hgok| exact Hh'|].
    destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia. }
  assert (Her2 : gz_er (Some (PDecomp.pd_ge g h e' mg))).
  { intros g1 E Hm1. injection E as <-.
    exact (PDecomp.pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehg) Hh' Hmo' Hm1). }
  assert (Hrok2 : rd_ok rd_eof (Some (PDecomp.pd_ge g h e' mg)) st2).
  { intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)). }
  subst h.
  destruct (grK_ba_call crs lvs Σ' st st2 m m2 g (PDecomp.pd_ge g 0 e' mg) acc Hinv
              (Lmono _ _ _ _ _ _ _ [] ERRNO_IV Hfr2 (Z.le_refl _) (fun _ _ => I))
              ltac:(change (x_have (g_x (PDecomp.pd_ge g 0 e' mg))) with 0; symmetry; exact Eh0) HBA)
    as (Hfr02 & Hclb & HBA2).
  assert (Hinv2 : grI (crs + cr_of FGz_error) (lvs + lv_of FGz_error) Σ2 st2 m2 (PDecomp.pd_ge g 0 e' mg)).
  { refine (conj Henv3 (conj Hfr02 (conj Hgf2 (conj Her2 (conj Hm (conj Hrok2 (conj Hclb
              (conj ART2 (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))))).
    - rewrite FRS2. exact FRS.
    - rewrite SP2. exact SP0.
    - rewrite VS2. exact VS0.
    - lia.
    - lia.
    - exact (live_keep_trans _ _ _ _ _ _ _ LK
               (live_keep_perm_r _ _ _ _ _ _ P2 (live_keep_perm_l _ _ _ _ _ _ HOperm LK2))). }
  assert (KAB : forall yq : word, usp + -272 <= bv_unsigned yq -> m2 yq = m yq).
  { intros yq Hyq. apply (Labove c st st2 m m2 (wz (usp + -272)) [] yq Hfr2); [rewrite grK_sp'; lia| exact I]. }
  exact (HK e' mg st2 m2 Σ2 FF2 fcc2 cf2 v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 He' Hinv2 HBA2 KAB Hfc2 STK2 MI2
           (asta_pin RT Σ2 _ _ cf2 HC')).
Qed.

(** gz_decomp(state) from gz_read's frame ([ra'] its return address) on a gzip handle with out empty, next_out the
    caller's buffer at [bp]: by its contract ([GzReadContractsA.gz_decomp_stmtA], [user = true]); on the empty file
    nothing is produced; the invariant with gz_decomp's budget spent, the memory above the frame's sp as it was. *)
Lemma grK_dcall : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (ga : G) (st : St)
    (m : mem) (acc : list Z) (bp ra' : Z)
    (t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config) (Q : G * list Z * Z -> St -> config -> Prop),
  crs + cr_of FGz_decomp <= cr_of FGz_read -> (lvs + lv_of FGz_decomp <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m ga -> grBA m ga acc -> mat_stable PM' -> fdfs_only PM' -> frm0 fc ->
  g_how ga = GZIP -> x_have (g_x ga) = 0 -> s_aout (g_strm ga) < 2 ^ 31 -> 0 <= bp < 2 ^ 63 ->
  rw_cells asegs m (A + GZ_OFF_STRM + 24) [C8 (wz bp); C4 (wz (s_aout (g_strm ga)))] ->
  0 <= ra' < 2 ^ 64 -> ra' mod 2 = 0 ->
  ASTA RT Σ' (pin PM' mo')
    (eq (entry_st (wz ra') (wz (usp + -272)) gp tp t0 t1 t2 y0 y1 (wz A) a1 a2 a3 a4 a5 a6 a7
                  y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 F fc GRDA_DECOMP m)) cf ->
  (forall (g1 : G) (r1 : Z) (st2 : St) (m2 : mem) (Σ2 : rts RT) (F2 : bvmap 5 word) (fc2 : bv 32) (cf2 : config)
          (v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 : word),
     grI (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp) Σ2 st2 m2 g1 -> grBA m2 g1 acc ->
     (r1 = 0 \/ r1 = -1) -> same_pos ga g1 -> (r1 = 0 -> g_eof g1 = 1) ->
     (forall yq : word, usp + -272 <= bv_unsigned yq -> m2 yq = m yq) ->
     frm0 fc2 -> stk asegs m2 lo (usp + -272) -> mem_inv asegs m2 ->
     ASTA RT Σ2 (pin (fun _ => True) (cfg_model cf2))
       (eq (MS (mkR (wz ra') (wz (usp + -272)) gp tp v0 v1 v2 y0 y1 (wz r1) e1 e2 e3 e4 e5 e6 e7 y2 y3 y4 y5 y6 y7 y8
                    y9 y10 y11 v3 v4 v5 v6) F2 (wz ra') fc2 None m2 (seg_rom asegs))) cf2 ->
     Q (g1, [], r1) st2 cf2) ->
  implMA (gz_decomp gops gfuel ga true) st Q cf.
Proof.
  intros crs lvs Σ' PM' mo' ga st m acc bp ra' t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11
         t3 t4 t5 t6 F fc cf Q Hbc Hbl Hinv HBA HM' HFD Hfc Ehg Eh0 Hao Hbp Hcz Hra Hra2 HA HQ.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof Hstk as (_ & _ & _ & Hs5).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (DECOMPA ga A bp true Ehg Eh0 Hao Hbp) as DC.
  unfold gz_contract_A, call_contract_A in DC. rewrite Hpcd in DC.
  eapply implMA_mono.
  { eapply DC.
    - exact Henv.
    - cbv beta. split; [| split; [exact Hcz| exact (grK_eca _ _ _ _ _ _ Henv0)]].
      split; [split; [exact Hgf| reflexivity]|]. split; [exact Hm|].
      split; [exact Her| exact Hrok].
    - constructor.
    - rewrite grK_sp'. lia.
    - rewrite grK_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - unfold call_ok. rewrite grK_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite grK_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA. }
  intros [[gb accd] rb] st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta. cbn [fst snd] in LK2.
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as (((Ee0 & Hr & Hmb & Hgfb & Herb & Hrokb) & Hposb & Hlrb) & Heofb & Hacc & _).
  cbn [fst snd] in Ee0, Hr, Hmb, Hgfb, Herb, Hrokb, Hposb, Hlrb, Heofb, Hacc, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite grK_sp' in STK2.
  rewrite (ret_pc_even ra' Hra Hra2) in HC'.
  rewrite gzw_wz in Ee0. subst e0. subst accd.
  pose proof Hposb as (P1 & P2 & P3 & P4 & P5).
  destruct (grK_ba_call crs lvs Σ' st st2 m m2 ga gb acc Hinv Hfr2 P4 HBA) as (Hfr02 & Hclb & HBA2).
  assert (Hinv2 : grI (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp) Σ2 st2 m2 gb).
  { refine (conj Henv2 (conj Hfr02 (conj Hgfb (conj Herb (conj Hmb (conj Hrokb (conj Hclb
              (conj ART2 (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))))).
    - rewrite FRS2. exact FRS.
    - rewrite SP2. exact SP0.
    - rewrite VS2. exact VS0.
    - lia.
    - lia.
    - exact (live_keep_trans _ _ _ _ _ _ _ LK LK2). }
  assert (KAB : forall yq : word, usp + -272 <= bv_unsigned yq -> m2 yq = m yq).
  { intros yq Hyq. apply (Labove c st st2 m m2 (wz (usp + -272)) ERRNO_IV yq Hfr2);
      [rewrite grK_sp'; lia| apply grK_out_errno; pose proof grK_facts as (_ & LO2 & _); lia]. }
  exact (HQ gb rb st2 m2 Σ2 F2 fc2 cf2 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 HBA2 Hr Hposb Heofb KAB Hfc2
           STK2 MI2 (asta_pin RT Σ2 _ _ cf2 HC')).
Qed.

(* ------------------------------------------------------------------------- *)
(* The copy loop                                                             *)
(* ------------------------------------------------------------------------- *)

(** What the return says of the caller's buffer, after writes [W] apart from it. *)
Lemma grK_ba_out : forall (m m' : mem) (g : G) (acc : list Z) (W : list (Z * Z)),
  grBA m g acc -> zlen acc <= len0 -> munch W m m' -> wmono asegs m m' -> (hb = true -> disjoint_from W Bf len0) ->
  if hb then bytes_at asegs m' Bf (gz_bytes acc) /\ GzReadContracts.rd_arr asegs m' Bf len0 else acc = [].
Proof.
  intros m m' g acc W HBA Hzl MU WM Hd. unfold grBA in HBA.
  destruct (Bool.bool_dec hb true) as [Hb|Hb].
  - rewrite Hb in HBA |- *. destruct HBA as (rest & Hba & Hrl & Hu).
    assert (Hz : 0 <= zlen acc) by (unfold zlen; lia).
    assert (Hall : u8arr asegs m Bf (gz_bytes acc ++ rest))
      by (apply ggA_u8arr_app; [exact Hba| rewrite ggA_len_gz_bytes; exact Hu]).
    assert (Hlen : Z.of_nat (length (gz_bytes acc ++ rest)) = len0)
      by (rewrite length_app, Nat2Z.inj_add, ggA_len_gz_bytes; lia).
    assert (Hall' : u8arr asegs m' Bf (gz_bytes acc ++ rest)).
    { eapply u8arr_transport; [exact Hall| exact MU| exact WM|]. rewrite Hlen. exact (Hd Hb). }
    split.
    + destruct Hall' as [Hb' _]. apply bytes_at_app in Hb'. exact (proj1 Hb').
    + exists (gz_bytes acc ++ rest). split; [exact Hlen| exact Hall'].
  - apply Bool.not_true_is_false in Hb. rewrite Hb in HBA |- *. exact (proj2 HBA).
Qed.

(** BRK: the loop left with [left <> 0] bytes still wanted and [acc] delivered: past := 1 when eof is set, and the
    return of [zlen acc] (the model's [pr_fin14]). *)
Lemma grA_brk : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G) (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x9 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config),
  crs <= cr_of FGz_read -> (lvs <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) -> mat_stable PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7
                 (wz (zlen acc)) x9 (wz SHB) x11 t3 t4 t5 t6) F (wz GRDA_BRK) fc None m (seg_rom asegs))) cf ->
  0 < left -> zlen acc <= len0 -> grBA m g acc -> gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (mret (pr_fin14 (g, acc, left))) st grQ cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3
         x4 x5 x6 x7 x9 x11 t3 t4 t5 t6 F fc cf Hcrs Hlvs Hinv FR HM' HA Hl Hzl HBA Hused Hfrom Hfc.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frM in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof past skip.
  destruct (Her g eq_refl Hm) as (_ & _ & _ & Heof & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Heofr : - 2 ^ 31 <= g_eof g < 2 ^ 31) by (clear - Heof; lia).
  unfold pr_fin14. cbn [fst snd].
  replace (negb (left =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; clear - Hl; lia).
  cbn [andb].
  destruct (Z.eq_dec (g_eof g) 0) as [E0|N0].
  - (* eof clear: the return *)
    replace (negb (g_eof g =? 0)) with false by (rewrite E0; reflexivity). cbv iota.
    rewrite E0 in GH.
    eapply (grK_exit crs lvs Σ' PM' mo' st m g g acc [] (fun m' => m' = m) F fc _ cf Hcrs Hlvs Hinv STKf HM' HA).
    + intros ms <-. eapply (grA_wbrk_ret RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact INA | exact FR | exact STK | exact GH | reflexivity | exact MI | lia | exact 0].
    + intros x _. exact I.
    + intros m' MU' WM'. apply (ART_of_munch RT AF Σ' m m' [] lo ART' LOW' MU' WM'). apply wclient_nil.
    + intros m' -> _ _ _. exact Hgf.
    + exact Her.
    + exact Hm.
    + exact Hrok.
    + reflexivity.
    + exact Hused.
    + exact Hzl.
    + exact Hfrom.
    + intros m' MU' WM'. exact (grK_ba_out m m' g acc [] HBA Hzl MU' WM' (fun _ => I)).
    + exact Hfc.
  - (* eof set: past := 1, the return *)
    replace (negb (g_eof g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact N0).
    cbv iota.
    eapply (grK_exit crs lvs Σ' PM' mo' st m g (set_past 1 g) acc [(A, A + 136)] _ F fc _ cf Hcrs Hlvs Hinv STKf HM' HA).
    + intros ms <-. eapply (grA_wbrk_past RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact N0 | exact Heofr | exact MI | lia
              | exact 0].
    + intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
      change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
      pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
      rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I].
    + intros m' MU' WM'. apply (ART_of_munch RT AF Σ' m m' _ lo ART' LOW' MU' WM').
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
      split; [exact INA| lia].
    + intros m' GH1 MU1 WM1 MI1. cbv beta in GH1.
      assert (Hinv1 : grI crs lvs Σ' st m' (set_past 1 g)).
      { eapply (grK_head_move crs lvs Σ' st m m' g (set_past 1 g) nxt nxt inp outp start (g_skip g) (g_skip g) ni no ti
                  to (g_how g) (g_eof g) (g_past g) 1 rst ao pad0 pad1 p1 p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng
                  Hfile L16 MU1 WM1 MI1); [ | | reflexivity ..| | ].
        - change (msg_addr addr (set_past 1 g)) with (msg_addr addr g).
          cbn [set_past g_x g_fd g_path g_size g_want g_direct g_junk g_again g_level g_strategy g_err x_have x_pos].
          exact GH1.
        - exact (sk_past_fields addr g inp outp nxt start (g_skip g) ni no (g_how g) (g_eof g) (g_past g) rst ao
                   Hfields Hm).
        - exact (sk_past_ok g Hgok).
        - exact (sk_past_er g Her). }
      destruct Hinv1 as (_ & _ & Hgf1 & _). exact Hgf1.
    + exact (sk_past_er g Her).
    + exact Hm.
    + exact (sk_rd_same rd_eof g (set_past 1 g) st Hrok eq_refl eq_refl).
    + reflexivity.
    + exact Hused.
    + exact Hzl.
    + exact Hfrom.
    + intros m' MU' WM'. apply (grK_ba_out m m' g acc [(A, A + 136)] HBA Hzl MU' WM').
      intros Hb. pose proof (grK_buf_apart crs lvs Σ' st m g Hb Hinv) as DA.
      cbn [disjoint_from]. split; [clear - DA; lia| exact I].
    + exact Hfc.
Qed.

(** M with out empty at the end of the input (x.have = 0, eof set; avail_in is 0 by [gz_er]), any fuel: inside a
    gzip member with no error yet, gz_error(state, Z_BUF_ERROR, "unexpected end of file") by its contract; then
    BRK. *)
Lemma grA_arm_end : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_error <= cr_of FGz_read -> (lvs + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRDA_M) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> 0 < left < 2 ^ 31 -> zlen acc <= len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel n g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4
         x9 t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He Hl Hzl HBA Hused Hfrom Hfc.
  destruct n as [|n].
  { cbn [gz_read_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof.
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _).
  pose proof Ok18 as Ok18i. unfold in_int in Ok18i.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Heof1 : g_eof g = 1) by (destruct Heof as [E|E]; [exfalso; exact (He E)| exact E]).
  assert (Heofr : - 2 ^ 31 <= g_eof g < 2 ^ 31) by (clear - Heof1; lia).
  assert (Hhowr : - 2 ^ 31 <= g_how g < 2 ^ 31) by (clear - Ehow; unfold LOOK, GZIP in Ehow; lia).
  assert (Hcrs : crs <= cr_of FGz_read) by (clear - Hbc Hc1; lia).
  assert (Hlvs : (lvs <= lv_of FGz_read)%nat) by (clear - Hbl; lia).
  assert (Hl0 : 0 < left) by (clear - Hl; lia).
  rewrite Eh0 in GH.
  pose proof Hzs as Hzs0. rewrite Eain in Hzs0. unfold GZ_OFF_STRM in Hzs0.
  (* no gz_error to raise: BRK *)
  assert (GO : (g_how g <> GZIP \/ g_err g <> 0) ->
               implMA (gret gops g) st
                 (fun g' s' c' => implMA (mret (g', acc, left)) s'
                                    (fun x s'' c'' => implMA (mret (pr_fin14 x)) s'' grQ c'') c') cf).
  { intros Hne. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (grA_wm_end_go RT AF) with (P := fun m' => m' = m);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact INA | exact FR | exact STK | exact GH | exact Hzs0 | reflexivity | exact Hl | exact He
              | exact Heofr | exact Hhowr | exact Ok18i | exact Hne | exact MI | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HB & HA1). clear HA1x.
    destruct HB as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x3' & x4' & x5' &
                    x6' & x7' & x9' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> &
                    FR1 & ST1 & -> & MU1 & WM1 & MI1).
    apply (implMA_retF nstep). cbv beta. apply (implMA_retF nstep). cbv beta.
    exact (grA_brk crs lvs Σ' PM' mo' st m g acc left k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' x1' a0' a1' a2' a3'
             a4' a5' a6' a7' x2' x3' x4' x5' x6' x7' x9' x11' t3' t4' t5' t6' F fc c1 Hcrs Hlvs Hinv FR1 HM' HA1 Hl0 Hzl
             HBA Hused Hfrom Hfc). }
  eapply grm14_end; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Eh0 | exact He
                              | exact Eain].
  destruct (Z.eqb_spec (g_how g) GZIP) as [Ehg|Nhg]; cbn [andb]; [| exact (GO (or_introl Nhg))].
  destruct (Z.eqb_spec (g_err g) Z_OK) as [Ee0|Nee]; [| exact (GO (or_intror Nee))].
  clear GO.
  (* gz_error(state, Z_BUF_ERROR, "unexpected end of file"), which returns to BRK *)
  rewrite Ehg in GH. rewrite Ee0 in GH.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (grA_wm_end_err RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
            | exact INA | exact FR | exact GH | exact Hzs0 | exact Hl | exact He | exact Heofr | exact MI | lia
            | exact 0]. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ' _ _ c2 HA2x) as (ms2 & (a3' & a4' & a5' & a6' & a7' & ->) & HA2).
  clear HA2x.
  eapply (grK_err crs lvs Σ' PM' mo' g st m acc GRDA_BRK t0 t1 t2 (wz A) (wz 4294967295) a3' a4' a5' a6' a7'
            (wz left) (wz (Bf + zlen acc)) x4 (wz left) (wz (A ≫ 3 + SHB)) (wz (A + 16)) (wz (zlen acc)) (wz 0)
            (wz SHB) (wz (A + 28)) t3 t4 t5 t6 F fc c2 _ Hbc Hbl Hinv HBA HM' HFD Hfc Eh0 Heof1 Ehg
            ltac:(unfold GRDA_BRK; lia) ltac:(unfold GRDA_BRK; reflexivity) HA2).
  intros e' mg st2 m2 Σ2 F2 fc2 cf2 v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 He' Hinv2 HBA2 KAB Hfc2 STK2 MI2 HA3.
  apply (implMA_retF nstep). cbv beta.
  assert (FR2 : rw_cells asegs m2 (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq. apply KAB. clear - Hyq. lia. }
  exact (grA_brk (crs + cr_of FGz_error) (lvs + lv_of FGz_error)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m2
           (PDecomp.pd_ge g 0 e' mg) acc left j0 j8 w16 w24 w32 w40 w48 j56 (wz GRDA_BRK) v0 v1 v2 (wz 4294967295)
           e0 e1 e2 e3 e4 e5 e6 e7 (wz left) (wz (Bf + zlen acc)) x4 (wz left) (wz (A ≫ 3 + SHB)) (wz (A + 16)) (wz 0)
           (wz (A + 28)) v3 v4 v5 v6 F2 fc2 cf2 Hbc Hbl Hinv2 FR2 mat_stable_true HA3 Hl0 Hzl HBA2 Hused Hfrom Hfc2).
Qed.

(** The copy loop from its head M, with [acc] delivered and [left] bytes still wanted, with [n] fuel: gz_read's
    post, by the model's [pr_fin14].  Budget: one gz_fetch or one gz_decomp, then one gz_error. *)
Definition grML (n : nat) : Prop :=
  forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St) (m : mem)
    (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRDA_M) fc None m (seg_rom asegs))) cf ->
  0 < left -> zlen acc + left = len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel n g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.

(** M with out empty and eof clear, how = LOOK or fewer bytes wanted than out holds: gz_fetch by its contract (on
    the empty file it leaves out empty); -1 is BRK, 0 comes with eof set: M again at the end of the input. *)
Lemma grA_arm_fetch : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRDA_M) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g = 0 -> (g_how g = LOOK \/ left < g_size g * 2) ->
  0 < left < 2 ^ 31 -> zlen acc <= len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel (S n) g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4
         x9 t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He0 Hsel Hl Hzl HBA Hused Hfrom Hfc.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & Hfile & Hgok & _ & Ehw & Eef & _ & _).
  subst how eof.
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hbcf : crs + cr_of FGz_fetch <= cr_of FGz_read) by (clear - Hbc Hc1; lia).
  assert (Hblf : (lvs + lv_of FGz_fetch <= lv_of FGz_read)%nat) by (clear - Hbl; lia).
  assert (Hl0 : 0 < left) by (clear - Hl; lia).
  assert (Hhowr : - 2 ^ 31 <= g_how g < 2 ^ 31) by (clear - Ehow; unfold LOOK, GZIP in Ehow; lia).
  assert (Hsz30 : 0 <= g_size g < 2 ^ 30) by (clear - Hsize Hwant; lia).
  rewrite Eh0, He0 in GH.
  eapply grm14_fetch; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Hl
                                | exact Eh0 | exact He0 | exact Hsel].
  (* to gz_fetch's call *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. destruct (Z.eq_dec (g_how g) LOOK) as [Ehl|Nhl].
    - rewrite Ehl in GH. eapply (grA_wm_tofetch_look RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact INA | exact FR | exact GH | exact Hl | exact MI | lia | exact 0].
    - assert (Hls : left < g_size g * 2) by (destruct Hsel as [E|E]; [exfalso; exact (Nhl E)| exact E]).
      eapply (grA_wm_tofetch_small RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact INA | exact FR | exact GH | exact Hl | exact Nhl | exact Hhowr | exact Hsz30 | exact Hls
              | exact MI | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & a2' & a3' & a4' & a5' & a6' & a7' & x4' & ->) & HA1).
  clear HA1x.
  eapply (grK_fcall crs lvs Σ' PM' mo' st m g (wz GRDA_RF2) t0 t1 t2 (wz A) (wz 4294967295)
            a1' a2' a3' a4' a5' a6' a7' (wz left) (wz (Bf + zlen acc)) x4' (wz left) (wz (A ≫ 3 + SHB)) (wz (A + 16))
            (wz (zlen acc)) (wz 0) (wz SHB) (wz (A + 28)) t3 t4 t5 t6 F fc c1 _ Hbcf Hblf Hinv HM' HFD Eh0 Hfc HA1).
  intros [g1 r1] st2 cf2 Σ2 HC FRS2 CR2 SP2 VS2 LV2 LK2. cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]] [Heofr _]].
  cbn [fst snd] in Ee0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1, Heofr, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite grK_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GRDA_RF2; lia).
  rewrite gzw_wz in Ee0. subst e0.
  assert (FR2 : rw_cells asegs m2 (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st2 m m2 (wz (usp + -272)) ERRNO_IV yq Hfr2); [rewrite grK_sp'; lia| apply grK_out_errno; lia]. }
  pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
  destruct (grK_ba_call crs lvs Σ' st st2 m m2 g g1 acc Hinv Hfr2 P4 HBA) as (Hfr02 & Hclb & HBA2).
  assert (Hused1 : gz_used g1 <= gz_used g0 + zlen acc) by (rewrite (same_pos_used g g1 Hpos1); exact Hused).
  assert (Hfrom1 : grFrom g1) by (split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)]).
  assert (Hh1 : x_have (g_x g1) = 0) by (rewrite P4; exact Eh0).
  assert (Hinv2 : grI (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch) Σ2 st2 m2 g1).
  { exact (conj Henv2 (conj Hfr02 (conj Hgf2 (conj Her1 (conj Hm1 (conj Hrok1 (conj Hclb (conj ART2
             (conj FRS2 (conj SP2 (conj VS2 (conj CR2 (conj LV2 LK2))))))))))))). }
  destruct (grK_rel st2 m2 g1 Hgf2 Hm1) as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 &
    past1 & rst1 & ao1 & pad01 & pad11 & p11 & p21 & GH1 & _ & _ & _ & _ & _ & _ & Hfile1 & _).
  rewrite Hh1 in GH1.
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { pose proof Henv2 as (_ & _ & Hlive2 & _). inversion Hlive2 as [|? ? H _]. cbn [fst snd] in H.
    rewrite <- Hfile1 in H. exact H. }
  assert (Hbe : crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read) by exact Hbc.
  assert (Hcx : crs + cr_of FGz_fetch <= cr_of FGz_read) by exact Hbcf.
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: M again, at the end of the input *)
    replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
    assert (Heof1 : g_eof g1 <> 0) by (rewrite (Heofr eq_refl); lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-.
      first [eapply (grA_wmf_more RT AF) with (P := fun m' => m' = m2) | eapply grA_wmf_more with (P := fun m' => m' = m2)];
        first [exact FR2 | exact STK2 | reflexivity | exact Hl | exact MI2 | exact HA0 | exact HA8 | exact HAh
              | exact HAlo' | exact LOS | exact LO | exact SPH | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HMs & HA3). clear HA3x.
    destruct HMs as (xra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & x23 & x43 & x93 & t33 & t43 &
                     t53 & t63 & m3 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> & FR3 & ST3 & -> & MU3 & WM3 & MI3).
    exact (grA_arm_end n (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) g1 st2 m2
             acc left k0 k8 v16 v24 v32 v40 v48 k56 xra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 x23 x43 x93 t33 t43
             t53 t63 FF2 fc2 c3 Hbe Hbl Hinv2 FR3 mat_stable_true fdfs_only_true HA3 Hh1 Heof1 Hl Hzl HBA2 Hused1 Hfrom1
             Hfc2).
  - (* -1 with nothing in out: BRK *)
    replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite Hh1; reflexivity). cbv iota.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-. eapply (grA_wmf_fail RT AF) with (P := fun m' => m' = m2);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
              | exact INA2 | exact FR2 | exact STK2 | exact GH1 | reflexivity | exact Hl | exact MI2 | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HB & HA3). clear HA3x.
    destruct HB as (xra' & t0' & t1' & t2' & x1' & a0' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & x2' & x3' & x4'' &
                    x5' & x6' & x7' & x9' & x11' & t3' & t4' & t5' & t6' & m3 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 &
                    -> & FR3 & ST3 & -> & MU3 & WM3 & MI3).
    apply (implMA_retF nstep). cbv beta.
    exact (grA_brk (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m2 g1 acc
             left k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' x1' a0' a1'' a2'' a3'' a4'' a5'' a6'' a7'' x2' x3' x4''
             x5' x6' x7' x9' x11' t3' t4' t5' t6' FF2 fc2 c3 Hcx Hblf Hinv2 FR3 mat_stable_true HA3 Hl0 Hzl HBA2 Hused1
             Hfrom1 Hfc2).
Qed.

(** M with out empty and eof clear on a gzip handle, at least a whole out wanted: avail_out := left, next_out :=
    buf, gz_decomp by its contract (on the empty file it produces nothing); -1 is BRK, 0 comes with eof set: M again
    at the end of the input. *)
Lemma grA_arm_decomp : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRDA_M) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g = 0 -> g_how g = GZIP -> g_size g * 2 <= left ->
  0 < left < 2 ^ 31 -> zlen acc + left = len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel (S n) g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4
         x9 t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He0 Ehg Hsz Hl Hacc HBA Hused Hfrom Hfc.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frM in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof.
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hzacc : 0 <= zlen acc) by (unfold zlen; lia).
  assert (Hzl : zlen acc <= len0) by (clear - Hacc Hl; lia).
  assert (Hl0 : 0 < left) by (clear - Hl; lia).
  assert (Hbcd : crs + cr_of FGz_decomp <= cr_of FGz_read) by (clear - Hbc Hc1; lia).
  assert (Hbld : (lvs + lv_of FGz_decomp <= lv_of FGz_read)%nat) by (clear - Hbl; lia).
  assert (Hsz30 : 0 <= g_size g < 2 ^ 30) by (clear - Hsize Hwant; lia).
  assert (Hbp : 0 <= Bf + zlen acc < 2 ^ 63).
  { destruct (Bool.bool_dec hb true) as [Hb|Hb].
    - destruct (HbE Hb) as (HBf0 & HBfh & _). clear - HBf0 HBfh Hzacc Hacc Hl. lia.
    - apply Bool.not_true_is_false in Hb. unfold grBA in HBA. rewrite Hb in HBA. destruct HBA as [_ Ea].
      rewrite Ea. change (zlen (@nil Z)) with 0. clear - HBf63. lia. }
  rewrite Eh0, He0, Ehg in GH.
  pose proof Hzs as Hzs0. rewrite Eain in Hzs0. unfold GZ_OFF_STRM in Hzs0.
  eapply grm14_decomp; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Hl
                                 | exact Eh0 | exact He0 | exact Ehg | exact Hsz].
  (* the two stores, to gz_decomp's call *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (grA_wm_todecomp RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
            | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact Hzs0 | exact Hl | exact Hsz30
            | exact Hsz | exact MI | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x)
    as (ms1 & (a1' & a2' & a3' & a4' & a5' & a6' & a7' & m1 & -> & FR1 & ST1 & GH1 & ZS1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  (* the handle gz_decomp gets *)
  assert (Hinv1 : grI crs lvs Σ' st m1 (set_aout left g)).
  { eapply (grK_zs_move crs lvs Σ' st m m1 g left (Bf + zlen acc) nxt inp outp start skip ni no ti to (g_how g)
              (g_eof g) past rst ao pad0 pad1 p1 p2 Hinv STKf Hfields Hmem Hz Hdisj Hrng Hfile L16
              ltac:(clear - Hl; lia) MU1 WM1 MI1).
    - rewrite Eh0, He0, Ehg. exact GH1.
    - unfold GZ_OFF_STRM. exact ZS1. }
  assert (HBA1 : grBA m1 (set_aout left g) acc).
  { apply (grK_ba_head crs lvs Σ' st m m1 g (set_aout left g) acc Hinv); [| intros _; exact Eh0| exact HBA].
    eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [clear - Hx; lia| exact I]. }
  assert (Hcz : rw_cells asegs m1 (A + GZ_OFF_STRM + 24) [C8 (wz (Bf + zlen acc)); C4 (wz (s_aout (g_strm (set_aout left g))))]).
  { change (s_aout (g_strm (set_aout left g))) with left. unfold GZ_OFF_STRM.
    exact (PGzfetchA.gfA_zs_out m1 _ _ _ _ _ _ _ _ _ ZS1). }
  eapply (grK_dcall crs lvs Σ' PM' mo' (set_aout left g) st m1 acc (Bf + zlen acc) GRDA_RD t0 t1 t2 (wz A)
            (wz 4294967295) a1' a2' a3' a4' a5' a6' a7' (wz left) (wz (Bf + zlen acc)) (wz left) (wz left)
            (wz (A ≫ 3 + SHB)) (wz (A + 16)) (wz (zlen acc)) (wz 0) (wz SHB) (wz (A + 28)) t3 t4 t5 t6 F fc c1 _
            Hbcd Hbld Hinv1 HBA1 HM' HFD Hfc Ehg Eh0 ltac:(change (s_aout (g_strm (set_aout left g))) with left; clear - Hl; lia)
            Hbp Hcz ltac:(unfold GRDA_RD; lia) ltac:(unfold GRDA_RD; reflexivity) HA1).
  intros g1 r1 st2 m2 Σ2 F2 fc2 cf2 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 HBA2 Hr Hpos1 Heofr KAB Hfc2 STK2 MI2
         HA3.
  cbv beta. cbn [fst snd].
  pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
  assert (Hh1 : x_have (g_x g1) = 0) by (rewrite P4; exact Eh0).
  rewrite (grA_dec0 g1 Hh1). rewrite Hh1, Z.sub_0_r, app_nil_r.
  assert (FR2 : rw_cells asegs m2 (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). intros yq Hyq. apply KAB. clear - Hyq. lia. }
  pose proof (stk_of_rw_cells asegs _ _ _ FR2) as STKf2. unfold grA_frM in STKf2.
  cbn [app cells_size csize Nat.add] in STKf2. replace (usp + -272 + Z.of_nat 272) with usp in STKf2 by lia.
  assert (Hused1 : gz_used g1 <= gz_used g0 + zlen acc).
  { rewrite (same_pos_used (set_aout left g) g1 Hpos1). exact Hused. }
  assert (Hfrom1 : grFrom g1) by (split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)]).
  pose proof Hinv2 as (Henv2 & _ & Hgf2 & Her2 & Hm2 & Hrok2 & _ & ART2 & _ & SP2 & _).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  destruct (grK_rel st2 m2 g1 Hgf2 Hm2) as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 &
    past1 & rst1 & ao1 & pad01 & pad11 & p11 & p21 & GHb & Hzsb & Hfieldsb & Hmemb & Hzb & Hdisjb & Hrngb & Hfileb &
    Hgokb & L16b & _).
  pose proof Hgokb as (_ & _ & Ok3b & _).
  rewrite Hh1 in GHb.
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { pose proof Henv2 as (_ & _ & Hlive2 & _). inversion Hlive2 as [|? ? H _]. cbn [fst snd] in H.
    rewrite <- Hfileb in H. exact H. }
  assert (Hpr : - 2 ^ 62 <= x_pos (g_x g1) <= 2 ^ 62) by (clear - Ok3b; unfold POS_MAX in Ok3b; lia).
  assert (Hgr : 0 <= zlen acc < 2 ^ 31) by (clear - Hzacc Hzl Hlen0; lia).
  assert (Hlh : 0 <= 0 < left) by (clear - Hl; lia).
  (* the head rewritten with the same values (x.have := 0, x.pos += 0): the invariant and the buffer after it *)
  assert (Hpd : forall m3 : mem, munch [(A, A + 136)] m2 m3 -> wmono asegs m2 m3 -> mem_inv asegs m3 ->
            rw_cells asegs m3 A
              (gunA_hd 0 nxt1 (x_pos (g_x g1) + 0) GZ_READ (g_fd g1) (addr (fst (g_path g1))) (g_size g1) (g_want g1)
                 inp1 outp1 (g_direct g1) (g_junk g1) how1 (g_again g1) start1 eof1 past1 (g_level g1) (g_strategy g1)
                 rst1 skip1 (g_err g1) (msg_addr addr g1) (firstn 4 pad01) (firstn 4 (skipn 12 pad01)) pad11) ->
            grI (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp) Σ2 st2 m3 g1 /\ grBA m3 g1 acc).
  { intros m3 MU3 WM3 MI3 GH3. rewrite Z.add_0_r in GH3. split.
    - eapply (grK_head_move (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp)%nat Σ2 st2 m2 m3 g1 g1 nxt1 nxt1 inp1 outp1
                start1 skip1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 past1 rst1 ao1 pad01 pad11 p11 p21 Hinv2 STKf2 Hzsb
                Hfieldsb Hmemb Hzb Hdisjb Hrngb Hfileb L16b MU3 WM3 MI3);
        [rewrite Hh1; exact GH3| exact Hfieldsb| reflexivity ..| exact Hgokb| exact Her2].
    - apply (grK_ba_head (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp)%nat Σ2 st2 m2 m3 g1 g1 acc Hinv2);
        [| intros _; exact Hh1| exact HBA2].
      eapply munch_weaken; [| exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [clear - Hx; lia| exact I]. }
  assert (Hbe : crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read) by exact Hbc.
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: M again, at the end of the input *)
    replace ((left =? 0) || (0 =? -1)) with false
      by (symmetry; apply orb_false_iff; split; [apply Z.eqb_neq; clear - Hl; lia| reflexivity]).
    cbv iota.
    assert (Heof1 : g_eof g1 <> 0) by (rewrite (Heofr eq_refl); lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true HA3).
    { intros ms <-. eapply (grA_wmd_more RT AF) with (h := 0);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
              | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact Hlh | exact (proj2 Hl) | exact Hpr
              | exact Hgr | exact MI2 | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HMs & HA4). clear HA3x.
    destruct HMs as (xra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & x23 & x43 & x93 & t33 & t43 &
                     t53 & t63 & m3 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> & FR3 & ST3 & GH3 & MU3 & WM3 & MI3).
    destruct (Hpd m3 MU3 WM3 MI3 GH3) as [Hinv3 HBA3].
    rewrite Z.sub_0_r, !Z.add_0_r in HA4.
    exact (grA_arm_end n (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp)%nat Σ2 (fun _ => True) (cfg_model cf2) g1 st2
             m3 acc left k0 k8 v16 v24 v32 v40 v48 k56 xra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 x23 x43 x93 t33
             t43 t53 t63 F2 fc2 c3 Hbe Hbl Hinv3 FR3 mat_stable_true fdfs_only_true HA4 Hh1 Heof1 Hl Hzl HBA3 Hused1
             Hfrom1 Hfc2).
  - (* -1: BRK *)
    replace ((left =? 0) || (-1 =? -1)) with true by (symmetry; apply orb_true_iff; right; reflexivity).
    cbv iota.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true HA3).
    { intros ms <-. eapply (grA_wmd_brk RT AF) with (h := 0);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
              | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact Hlh | exact (proj2 Hl) | exact Hpr
              | exact Hgr | exact MI2 | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HB & HA4). clear HA3x.
    destruct HB as (xra' & t0' & t1' & t2' & x1' & a0' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & x2' & x3' & x4' &
                    x5' & x6' & x7' & x9' & x11' & t3' & t4' & t5' & t6' & m3 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 &
                    -> & FR3 & ST3 & GH3 & MU3 & WM3 & MI3).
    destruct (Hpd m3 MU3 WM3 MI3 GH3) as [Hinv3 HBA3].
    rewrite Z.add_0_r in HA4.
    apply (implMA_retF nstep). cbv beta.
    exact (grA_brk (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m3 g1 acc
             left k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' x1' a0' a1'' a2'' a3'' a4'' a5'' a6'' a7'' x2' x3' x4'
             x5' x6' x7' x9' x11' t3' t4' t5' t6' F2 fc2 c3 Hbcd Hbld Hinv3 FR3 mat_stable_true HA4 Hl0 Hzl HBA3 Hused1
             Hfrom1 Hfc2).
Qed.

(** __asan_memcpy returned (RC) with [k] bytes of out copied behind [acc0] ([accN] now in the caller's buffer):
    x.next, x.have and x.pos stepped; no more wanted: the return; an error set (a deferred one): BRK; else M
    again. *)
Lemma grA_cpy_tail : forall n, grML n ->
  forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem) (g : G)
    (acc0 accN : list Z) (rest : list byte) (k nxt left : Z) (op : ptr) (j0 j8 : list byte)
    (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (u0 u1 u2 a0 a1 a2 a3 a4 a5 a6 a7 x2 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  hb = true -> grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR (wz GRDA_RC) u0 u1 u2 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz k) (wz k) u3 u4 u5 u6 (Bf + zlen acc0) left
                 (zlen acc0))
             F (wz GRDA_RC) fc None m (seg_rom asegs))) cf ->
  b_ptr (g_out g) = Some op -> nxt = addr op + x_next (g_x g) -> x_have (g_x g) <> 0 ->
  0 < k <= x_have (g_x g) -> k <= left -> zlen accN = zlen acc0 + k -> zlen acc0 + left = len0 ->
  u8arr asegs m Bf (gz_bytes accN) -> Z.of_nat (length rest) = len0 - zlen accN -> u8arr asegs m (Bf + zlen accN) rest ->
  gz_used g <= gz_used g0 + zlen acc0 -> grFrom g -> frm0 fc ->
  implMA (if (left - k =? 0) || negb (g_err g =? Z_OK)
          then mret (pr_upd g k, accN, left - k)
          else gz_read_loop gops gfuel n (pr_upd g k) (left - k) accN)
    st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros n IH crs lvs Σ' PM' mo' st m g acc0 accN rest k nxt left op j0 j8 w16 w24 w32 w40 w48 j56 u0 u1 u2 a0 a1 a2 a3
         a4 a5 a6 a7 x2 u3 u4 u5 u6 F fc cf Hb1 Hb2 Hb3 Hb4 Hb Hinv FR HM' HFD HA Eop Enxt Hh Hk Hkl HlN Hacc Hba Hrl Hu
         Hused Hfrom Hfc.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frM in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
  destruct (HbE Hb) as (HBf0 & HBfh & HclE & HhomeE & HaccE & HrngE & HU).
  destruct (grK_rel st m g Hgf Hm) as (nxt2 & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & _ & _ & _ & Esk).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfdn & Herr & Hz0 & Hz1 & Hmok & Hby
                                  & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  pose proof (gz_used_ok g Hgok) as Eu.
  pose proof HU as HU'.
  unfold POS_MAX in Ok3, HU'.
  pose proof Ok18 as Ok18i. unfold in_int in Ok18i.
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  assert (Hs : g_size g <> 0) by (intros E; specialize (Hhv Hh); lia).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (F2 Hol) as (op2 & Eop2 & Eoutp). rewrite Eop in Eop2. injection Eop2 as <-.
  pose proof (F3 Hol (fun _ => Hh)) as Enxt2. rewrite Eoutp, <- Enxt in Enxt2. subst nxt2.
  specialize (Hhv Hh).
  assert (Hown : In (op, zlen (b_data (g_out g))) (owned (Some g))) by (right; apply in_owned_out; [exact Hs| exact Eop]).
  assert (INO : In (addr op, zlen (b_data (g_out g))) (rt_live RT Σ')).
  { rewrite Forall_forall in Hlive. exact (Hlive _ Hown). }
  pose proof (af_live_range RT AF Σ' m _ _ ART' INO) as (Op0 & _).
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow. rewrite Forall_forall in Hbelow.
  pose proof (Hbelow _ (in_fp addr _ _ Hown)) as Bo. cbn [fst snd] in Bo.
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (rng_top RT AF Σ mE Bf len0 HartE HrngE) as (_ & HBtop). unfold USTACK_TOP in HBtop.
  pose proof (grK_buf_apart crs lvs Σ' st m g Hb Hinv) as DA.
  assert (Hzacc : 0 <= zlen acc0) by (unfold zlen; lia).
  assert (HzN : 0 <= zlen accN) by (unfold zlen; lia).
  assert (Hcrs : crs <= cr_of FGz_read) by (clear - Hb1 Hc0 Hc1; lia).
  assert (Hlvs : (lvs <= lv_of FGz_read)%nat) by (clear - Hb3; lia).
  assert (Hpk : x_pos (g_x g) + k <= POS_MAX)
    by (unfold POS_MAX; clear - Eu Ok16 Hused Hkl Hacc HU'; lia).
  (* the invariant for the handle after the step over [k] bytes, from the head the walks leave *)
  assert (HMV : forall (m1 : mem), munch [(A, A + 136)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
            rw_cells asegs m1 A
              (gunA_hd (x_have (g_x g) - k) (nxt + k) (x_pos (g_x g) + k) GZ_READ (g_fd g) (addr (fst (g_path g)))
                 (g_size g) (g_want g) inp outp (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g)
                 (g_strategy g) rst skip (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
            grI crs lvs Σ' st m1 (pr_upd g k)).
  { intros m1 MU1 WM1 MI1 GH1.
    eapply (grK_head_move crs lvs Σ' st m m1 g (pr_upd g k) nxt (nxt + k) inp outp start skip skip ni no ti to how eof
              past past rst ao pad0 pad1 p1 p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1);
      [exact GH1| | reflexivity ..| | ].
    - apply pr_upd_fields; [exact Hfields| exact Hm| exact Hk].
    - apply pr_upd_ok; [exact Hgok| exact Her| exact Hm| exact Hk| exact Hpk].
    - exact (pr_upd_er g k Her Hm Hk). }
  (* the caller's buffer after the head's stores *)
  assert (HBAN : forall m1 : mem, munch [(A, A + 136)] m m1 -> grBA m1 (pr_upd g k) accN).
  { intros m1 MU1. unfold grBA. rewrite Hb. exists rest. split; [| split; [exact Hrl|]].
    - apply (grA_u8arr_agree m m1 _ _ Hba). intros x Hx. rewrite ggA_len_gz_bytes in Hx.
      apply MU1. cbn [outside]. split; [clear - DA Hx HzN Hrl; lia| exact I].
    - apply (grA_u8arr_agree m m1 _ _ Hu). intros x Hx.
      apply MU1. cbn [outside]. split; [clear - DA Hx HzN Hrl; lia| exact I]. }
  assert (Hused' : gz_used (pr_upd g k) <= gz_used g0 + zlen accN).
  { unfold gz_used in *. unfold pr_upd. cbn [set_pos set_xnext set_have set_x g_x x_pos g_seek g_skip].
    clear - Hused HlN. lia. }
  assert (Hfrom' : grFrom (pr_upd g k)).
  { destruct Hfrom as [Hf1' Hf2']. split; [exact Hf1'|]. unfold pr_upd. cbn [set_pos set_x g_x x_pos].
    clear - Hf2' Hk. lia. }
  assert (HzlN : zlen accN <= len0) by (clear - HlN Hacc Hkl; lia).
  (* the walks' ranges *)
  assert (Hhv31 : x_have (g_x g) < 2 ^ 31) by (clear - Ok1; lia).
  assert (Hnx : 0 <= nxt < 2 ^ 62)
    by (clear - Enxt Op0 Bo Elo Ok2 LO SPH; unfold USTACK_TOP in SPH; lia).
  assert (Hbp : 0 <= Bf + zlen acc0 < 2 ^ 62) by (clear - HBf0 HBtop Hzacc Hacc Hkl Hk; lia).
  assert (Hgot : 0 <= zlen acc0 < 2 ^ 31) by (clear - Hzacc Hacc Hkl Hk Hlen0; lia).
  destruct (Z.eq_dec (left - k) 0) as [El|Nl].
  - (* all the wanted bytes delivered: the return *)
    replace ((left - k =? 0) || negb (g_err g =? Z_OK)) with true by (rewrite El; reflexivity). cbv iota.
    apply (implMA_retF nstep). cbv beta.
    unfold pr_fin14. cbn [fst snd]. rewrite El. cbn [Z.eqb negb andb].
    replace (wz left) with (wz k) in HA by (f_equal; clear - El; lia).
    eapply (grK_exit crs lvs Σ' PM' mo' st m g (pr_upd g k) accN [(A, A + 136)] _ F fc _ cf Hcrs Hlvs Hinv STKf HM' HA).
    + intros ms <-. rewrite HlN. eapply (grA_wcpy_end RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact Hk | exact Hhv31 | exact Hnx
              | exact Ok3 | exact Hbp | exact Hgot | exact Ok18i | exact MI | lia | exact 0].
    + intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
      change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
      pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
      rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I].
    + intros m' MU' WM'. apply (ART_of_munch RT AF Σ' m m' _ lo ART' LOW' MU' WM').
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
      split; [exact INA| lia].
    + intros m' GH1 MU1 WM1 MI1. cbv beta in GH1.
      destruct (HMV m' MU1 WM1 MI1 GH1) as (_ & _ & Hgf1 & _). exact Hgf1.
    + exact (pr_upd_er g k Her Hm Hk).
    + exact Hm.
    + exact (sk_rd_same rd_eof g (pr_upd g k) st Hrok eq_refl eq_refl).
    + reflexivity.
    + exact Hused'.
    + exact HzlN.
    + exact Hfrom'.
    + intros m' MU' WM'.
      assert (HBA0 : grBA m g accN) by (unfold grBA; rewrite Hb; exists rest; exact (conj Hba (conj Hrl Hu))).
      apply (grK_ba_out m m' g accN [(A, A + 136)] HBA0 HzlN MU' WM').
      intros _. cbn [disjoint_from]. split; [clear - DA; lia| exact I].
    + exact Hfc.
  - replace (left - k =? 0) with false by (symmetry; apply Z.eqb_neq; exact Nl). cbn [orb].
    assert (Hl31 : k < left < 2 ^ 31) by (clear - Nl Hkl Hacc Hzacc Hlen0; lia).
    destruct (Z.eqb_spec (g_err g) Z_OK) as [Ee0|Nee]; cbn [negb]; cbv iota.
    + (* no error: M again *)
      unfold Z_OK in Ee0. rewrite Ee0 in GH.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. eapply (grA_wcpy_more RT AF);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact Hk | exact Hhv31 | exact Hl31
                | exact Hnx | exact Ok3 | exact Hbp | exact Hgot | exact MI | lia | exact 0]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HMs & HA1). clear HA1x.
      destruct HMs as (xra1 & t01 & t11 & t21 & a01 & a11 & a21 & a31 & a41 & a51 & a61 & a71 & x21 & x41 & x91 & t31 & t41 &
                       t51 & t61 & m1 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> & FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
      rewrite <- Ee0 in GH1.
      pose proof (HMV m1 MU1 WM1 MI1 GH1) as Hinv1.
      replace (Bf + zlen acc0 + k) with (Bf + zlen accN) in HA1 by (clear - HlN; lia).
      replace (zlen acc0 + k) with (zlen accN) in HA1 by (clear - HlN; lia).
      exact (IH crs lvs Σ' PM' mo' (pr_upd g k) st m1 accN (left - k) k0 k8 v16 v24 v32 v40 v48 k56 xra1 t01 t11 t21 a01
               a11 a21 a31 a41 a51 a61 a71 x21 x41 x91 t31 t41 t51 t61 F fc c1 Hb1 Hb2 Hb3 Hb4 Hinv1 FR1 HM' HFD HA1
               ltac:(clear - Hl31; lia) ltac:(clear - HlN Hacc; lia) (HBAN m1 MU1) Hused' Hfrom' Hfc).
    + (* an error is set: BRK *)
      unfold Z_OK in Nee.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. eapply (grA_wcpy_brk RT AF);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact Hk | exact Hhv31 | exact Hl31
                | exact Hnx | exact Ok3 | exact Hbp | exact Hgot | exact Nee | exact Ok18i | exact MI | lia
                | exact 0]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HB & HA1). clear HA1x.
      destruct HB as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x3' & x4' & x5' &
                      x6' & x7' & x9' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> &
                      FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
      pose proof (HMV m1 MU1 WM1 MI1 GH1) as Hinv1.
      replace (zlen acc0 + k) with (zlen accN) in HA1 by (clear - HlN; lia).
      apply (implMA_retF nstep). cbv beta.
      exact (grA_brk crs lvs Σ' PM' mo' st m1 (pr_upd g k) accN (left - k) k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2'
               x1' a0' a1' a2' a3' a4' a5' a6' a7' x2' x3' x4' x5' x6' x7' x9' x11' t3' t4' t5' t6' F fc c1 Hcrs Hlvs
               Hinv1 FR1 HM' HA1 ltac:(clear - Hl31; lia) HzlN (HBAN m1 MU1) Hused' Hfrom' Hfc).
Qed.

(** M with bytes in out (so there is a buffer): k = min(x.have, left) of them copied by __asan_memcpy, then
    [grA_cpy_tail]. *)
Lemma grA_arm_cpy : forall n, grML n ->
  forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St) (m : mem)
    (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRDA_M) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) <> 0 -> 0 < left -> zlen acc + left = len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel (S n) g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros n IH crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2
         x4 x9 t3 t4 t5 t6 F fc cf Hb1 Hb2 Hb3 Hb4 Hinv FR HM' HFD HA Hh Hl Hacc HBA Hused Hfrom Hfc.
  assert (Hb : hb = true).
  { destruct (Bool.bool_dec hb true) as [E|E]; [exact E|]. exfalso. apply Bool.not_true_is_false in E.
    unfold grBA in HBA. rewrite E in HBA. exact (Hh (proj1 HBA)). }
  unfold grBA in HBA. rewrite Hb in HBA. destruct HBA as (rest & Hba & Hrl & Hu).
  destruct (HbE Hb) as (HBf0 & HBfh & HclE & HhomeE & HaccE & HrngE & HU).
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frM in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -272)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite grK_sp'; lia) ltac:(rewrite grK_sp'; exact STKf)) as Henvsp.
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & _).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfdn & Herr & Hz0 & Hz1 & Hmok & Hby
                                  & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  assert (Hs : g_size g <> 0) by (intros E; specialize (Hhv Hh); lia).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (F2 Hol) as (op & Eop & Eoutp).
  pose proof (F3 Hol (fun _ => Hh)) as Enxt.
  specialize (Hhv Hh).
  destruct Hmem as (_ & Hmout & _).
  pose proof (Hmout Hol) as Uout. rewrite Eoutp in Uout.
  assert (Hown : In (op, zlen (b_data (g_out g))) (owned (Some g))) by (right; apply in_owned_out; [exact Hs| exact Eop]).
  assert (INO : In (addr op, zlen (b_data (g_out g))) (rt_live RT Σ')).
  { rewrite Forall_forall in Hlive. exact (Hlive _ Hown). }
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow. rewrite Forall_forall in Hbelow.
  pose proof (Hbelow _ (in_fp addr _ _ Hown)) as Bo. cbn [fst snd] in Bo.
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ Henvsp (Hcl Hb)) as Hsep. rewrite Forall_forall in Hsep.
  pose proof (Hsep _ (in_fp addr _ _ Hown)) as Dout. cbn [fst snd] in Dout.
  pose proof (af_live_range RT AF Σ' m _ _ ART' INO) as (Op0 & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hzacc : 0 <= zlen acc) by (unfold zlen; lia).
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  assert (Hhv0 : 0 < x_have (g_x g)) by (clear - Ok1 Hh; lia).
  assert (Hh31 : 0 < x_have (g_x g) < 2 ^ 31) by (clear - Hhv0 Ok1; lia).
  assert (Hl31 : 0 < left < 2 ^ 31) by (clear - Hl Hacc Hzacc Hlen0; lia).
  eapply grm14_cpy; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Hl31
                              | exact Hh].
  rewrite (Z.min_comm left (x_have (g_x g))).
  set (k := Z.min (x_have (g_x g)) left) in *.
  set (w := lsub (b_data (g_out g)) (x_next (g_x g)) k) in *.
  set (buf := skipn (Z.to_nat (x_next (g_x g))) (gz_bytes (b_data (g_out g)))).
  destruct (pr_u8arr_splitA m (addr op) (gz_bytes (b_data (g_out g))) (x_next (g_x g)) Uout
              ltac:(rewrite ggA_len_gz_bytes; unfold zlen in *; lia)) as [_ Ubuf].
  rewrite Eoutp in Enxt. rewrite <- Enxt in Ubuf. pose proof (proj1 Ubuf) as Hbuf. fold buf in Hbuf.
  assert (Lbuf : Z.of_nat (length buf) = x_have (g_x g))
    by (unfold buf; rewrite length_skipn, <- (ggA_len_gz_bytes (b_data (g_out g))) in *; unfold zlen in *; lia).
  assert (Ew : firstn (Z.to_nat k) buf = gz_bytes w).
  { unfold buf, w, lsub, gz_bytes. rewrite skipn_map, firstn_map. reflexivity. }
  assert (Hk31 : 0 < k < 2 ^ 31) by (unfold k; clear - Hh31 Hl31; lia).
  assert (Hk0 : 0 < k) by (clear - Hk31; lia).
  assert (Hkh : k <= x_have (g_x g)) by (unfold k; apply Z.le_min_l).
  assert (Hkl : k <= left) by (unfold k; apply Z.le_min_r).
  assert (Lw : zlen w = k).
  { unfold w, lsub, zlen. rewrite length_firstn, length_skipn. unfold zlen in Elo. clear - Elo Hhv Hkh Hk0 Ok2. lia. }
  assert (Hnx : 0 <= nxt < 2 ^ 62) by (clear - Enxt Op0 Bo Elo Ok2 LO SPH; unfold USTACK_TOP in SPH; lia).
  assert (Hkb : k <= Z.of_nat (length buf)) by (clear - Hkh Lbuf; lia).
  assert (Hop1 : addr op <= nxt) by (clear - Enxt Ok2; lia).
  assert (Hop2k : nxt + k <= addr op + zlen (b_data (g_out g))) by (clear - Lbuf Enxt Hhv Elo Hkb; lia).
  assert (Hak : zlen acc + k <= len0) by (clear - Hacc Hkl; lia).
  assert (Hsepo : Bf + len0 <= addr op \/ addr op + zlen (b_data (g_out g)) <= Bf) by (clear - Dout; lia).
  assert (Hbw : bytes_at asegs m nxt (gz_bytes w)).
  { rewrite <- (firstn_skipn (Z.to_nat k) buf) in Hbuf. apply bytes_at_app in Hbuf. destruct Hbuf as [Hb' _].
    rewrite Ew in Hb'. exact Hb'. }
  (* to __asan_memcpy's entry *)
  apply grA_if_implMA.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (grA_wm_tocpy RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
            | exact INA | exact FR | exact GH | exact Hh31 | exact Hl31 | exact Hnx | exact MI | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a3' & a4' & a5' & a6' & a7' & ->) & HA1). clear HA1x.
  fold k in HA1.
  eapply (grK_cpy crs lvs Σ' PM' mo' st m g acc rest w k nxt left (addr op) (zlen (b_data (g_out g))) j0 j8 w16 w24 w32
            w40 w48 j56 t0 t1 t2 a3' a4' a5' a6' a7' t3 t4 t5 t6 F fc c1 _ _ Hb Hinv FR HM' HFD HA1 Hk0 Hak Lw Hba Hrl
            Hu Hbw INO Hop1 Hop2k Bo Op0 Hsepo).
  intros m6 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 Fq6 c6 Hinv6 KA6 FR6 Hb6 Hu6 HA6.
  assert (HlN : zlen (acc ++ w) = zlen acc + k)
    by (rewrite <- Lw; unfold zlen; rewrite length_app, Nat2Z.inj_add; reflexivity).
  assert (Hrl' : Z.of_nat (length (skipn (Z.to_nat k) rest)) = len0 - zlen (acc ++ w))
    by (rewrite HlN, length_skipn; clear - Hrl Hk0 Hak; lia).
  exact (grA_cpy_tail n IH crs lvs Σ' PM' mo' st m6 g acc (acc ++ w) (skipn (Z.to_nat k) rest) k nxt left op j0 j8 w16
           w24 w32 w40 w48 j56 u0 u1 u2 (wz (Bf + zlen acc)) e1 e2 e3 e4 e5 e6 e7 (wz left) u3 u4 u5 u6 Fq6 fc c6 Hb1 Hb2
           Hb3 Hb4 Hb Hinv6 FR6 HM' HFD HA6 Eop Enxt Hh (conj Hk0 Hkh) Hkl HlN Hacc Hb6 Hrl' Hu6 Hused Hfrom Hfc).
Qed.

(** The copy loop, any fuel. *)
Theorem grA_loop : forall n, grML n.
Proof.
  induction n as [|n IH].
  { intros crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4
           x9 t3 t4 t5 t6 F fc cf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
    cbn [gz_read_loop]. rewrite gunr_munr. apply implMA_unr. }
  intros crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4
         x9 t3 t4 t5 t6 F fc cf Hb1 Hb2 Hb3 Hb4 Hinv FR HM' HFD HA Hl Hacc HBA Hused Hfrom Hfc.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Nh0].
  2: { exact (grA_arm_cpy n IH crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2
                a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 F fc cf Hb1 Hb2 Hb3 Hb4 Hinv FR HM' HFD HA Nh0 Hl Hacc HBA Hused
                Hfrom Hfc). }
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (_ & _ & _ & Her & Hm & _).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & _).
  assert (Hzacc : 0 <= zlen acc) by (unfold zlen; lia).
  assert (Hl31 : 0 < left < 2 ^ 31) by (clear - Hl Hacc Hzacc Hlen0; lia).
  assert (Hzl : zlen acc <= len0) by (clear - Hacc Hl; lia).
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
  2: { assert (Hbe : crs + cr_of FGz_error <= cr_of FGz_read) by (clear - Hb1 Hc0; lia).
       assert (Hble : (lvs + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hb3; lia).
       exact (grA_arm_end (S n) crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2
                a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 F fc cf Hbe Hble Hinv FR HM' HFD HA Eh0 He Hl31 Hzl HBA Hused Hfrom
                Hfc). }
  destruct (Z.eq_dec (g_how g) LOOK) as [Ehl|Nhl].
  { exact (grA_arm_fetch n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4
             a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 F fc cf Hb1 Hb3 Hinv FR HM' HFD HA Eh0 He0 (or_introl Ehl) Hl31 Hzl HBA Hused
             Hfrom Hfc). }
  destruct (Z_lt_le_dec left (g_size g * 2)) as [Hsm|Hbg].
  { exact (grA_arm_fetch n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4
             a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 F fc cf Hb1 Hb3 Hinv FR HM' HFD HA Eh0 He0 (or_intror Hsm) Hl31 Hzl HBA Hused
             Hfrom Hfc). }
  assert (Ehg : g_how g = GZIP) by (destruct Ehow as [E|(E & _)]; [exfalso; exact (Nhl E)| exact E]).
  exact (grA_arm_decomp n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4
           a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 F fc cf Hb2 Hb4 Hinv FR HM' HFD HA Eh0 He0 Ehg Hbg Hl31 Hacc HBA Hused Hfrom
           Hfc).
Qed.

(* ------------------------------------------------------------------------- *)
(* The set-up, the skip loop, the entry                                      *)
(* ------------------------------------------------------------------------- *)

Local Notation frS := (grA_frS A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation frL := (grA_frL A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

(** After writes inside gz_read's frame: what [grBA] says (the caller's buffer is not in the frame). *)
Lemma grK_ba_frame : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G) (acc : list Z),
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp -> munch [(usp - 272, usp)] m m' -> grBA m g acc ->
  grBA m' g acc.
Proof.
  intros crs lvs Σ' st m m' g acc Hinv STKf MU HBA.
  unfold grBA in *. destruct (Bool.bool_dec hb true) as [Hb|Hb].
  - pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
    pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
    pose proof Hclaws as (Lcf & Lck & Lcs).
    pose proof HenvE as (HenvE0 & _).
    pose proof Hinv as (Henv & _ & _ & _ & _ & _ & Hcl & _).
    pose proof Henv as (Henv0 & _).
    pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -272)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                  ltac:(rewrite grK_sp'; lia) ltac:(rewrite grK_sp'; exact STKf)) as Henvsp.
    pose proof (Lcs _ _ _ _ _ _ _ _ _ Henvsp (Hcl Hb)) as Hbfs.
    rewrite Hb in HBA |- *. destruct HBA as (rest & Hba & Hrl & Hu).
    assert (Hz : 0 <= zlen acc) by (unfold zlen; lia).
    exists rest. split; [| split; [exact Hrl|]].
    + apply (grA_u8arr_agree m m' _ _ Hba). intros x Hx. apply MU. cbn [outside]. split; [| exact I].
      rewrite ggA_len_gz_bytes in Hx. lia.
    + apply (grA_u8arr_agree m m' _ _ Hu). intros x Hx. apply MU. cbn [outside]. split; [| exact I]. lia.
  - apply Bool.not_true_is_false in Hb. rewrite Hb in HBA |- *. exact HBA.
Qed.

(** S: the copy loop's set-up (writes inside the frame), to its head M with nothing delivered. *)
Lemma grA_setup : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 : list byte) (w112 : word) (j136 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (cf : config) {T : Type} (act : @M St T) (Q : T -> St -> config -> Prop),
  grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frS j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136) ->
  mat_stable PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz Bf) x4 (wz len0) x6
                 (wz (A + 16)) x8 x9 (wz SHB) x11 t3 t4 t5 t6) F (wz GRDA_S) fc None m (seg_rom asegs))) cf ->
  grBA m g [] ->
  (forall (m1 : mem) (k0 k8 : list byte) (v16 v24 v32 v40 v48 : word) (k56 : list byte)
          (xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x9' t3' t4' t5' t6' : word) (c1 : config),
     grI crs lvs Σ' st m1 g -> rw_cells asegs m1 (usp + -272) (frM k0 k8 v16 v24 v32 v40 v48 k56) -> grBA m1 g [] ->
     ASTA RT Σ' (pin PM' mo')
       (eq (MS (gMR xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x9' t3' t4' t5' t6' (Bf + zlen (@nil Z))
                    len0 (zlen (@nil Z)))
                F (wz GRDA_M) fc None m1 (seg_rom asegs))) c1 ->
     implMA act st Q c1) ->
  implMA act st Q cf.
Proof.
  intros crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6
         j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc cf T act Q Hinv FR HM' HA HBA HK.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frS in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-.
    eapply (grA_wms RT AF) with (P := fun m' => gzh st m' A (Some g));
      first [exact ART' | exact LOW' | exact FR | exact STK | exact MI | exact Hgf
            | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
            | (intros m' MU' WM' Hg';
               apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hg'
                        (proj1 (pf_api_read g Her Hm g eq_refl)));
               apply (disj_all_keeps asegs _ _ m m' MU' WM'); unfold disj_all; refine (Forall_impl _ _ Hbelow);
               intros [x y] Hxy; cbn [fst snd disjoint_from] in Hxy |- *; split; [lia| exact I])
            | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HMs & HA1). clear HA1x.
  destruct HMs as (xra1 & t01 & t11 & t21 & a01 & a11 & a21 & a31 & a41 & a51 & a61 & a71 & x21 & x41 & x91 & t31 & t41 &
                   t51 & t61 & m1 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> & FR1 & ST1 & Hgf1 & MU1 & WM1 & MI1).
  assert (Hsub : sub_fp [(usp - 272, usp)] ((lo, usp) :: fp_of addr (owned (Some g)))).
  { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  pose proof (grK_inv_write crs lvs Σ' st m m1 g g [(usp - 272, usp)] Hinv STKf MU1 Hsub WM1 MI1
                (fun m'' MU' WM' => ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM'
                   ltac:(apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia))
                Hgf1 Her Hm Hrok eq_refl) as Hinv1.
  pose proof (grK_ba_frame crs lvs Σ' st m m1 g [] Hinv STKf MU1 HBA) as HBA1.
  replace (wz Bf) with (wz (Bf + zlen (@nil Z))) in HA1 by (f_equal; unfold zlen; cbn; lia).
  exact (HK m1 k0 k8 v16 v24 v32 v40 v48 k56 xra1 t01 t11 t21 a01 a11 a21 a31 a41 a51 a61 a71 x21 x41 x91 t31 t41 t51
           t61 c1 Hinv1 FR1 HBA1 HA1).
Qed.

(** From S, nothing delivered: the copy loop. *)
Lemma grA_s_loop : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 : list byte) (w112 : word) (j136 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frS j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz Bf) x4 (wz len0) x6
                 (wz (A + 16)) x8 x9 (wz SHB) x11 t3 t4 t5 t6) F (wz GRDA_S) fc None m (seg_rom asegs))) cf ->
  grBA m g [] -> gz_used g <= gz_used g0 -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel gfuel g len0 []) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6
         j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc cf Hb1 Hb2 Hb3 Hb4 Hinv FR HM' HFD HA HBA
         Hused Hfrom Hfc.
  eapply (grA_setup crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6
            j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc cf _ _ Hinv FR HM' HA HBA).
  intros m1 k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x9' t3' t4' t5' t6' c1
         Hinv1 FR1 HBA1 HA1.
  exact (grA_loop gfuel crs lvs Σ' PM' mo' g st m1 [] len0 k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1' a2' a3'
           a4' a5' a6' a7' x2' x4' x9' t3' t4' t5' t6' F fc c1 Hb1 Hb2 Hb3 Hb4 Hinv1 FR1 HM' HFD HA1 (proj1 Hlen0)
           (Z.add_0_l len0) HBA1 ltac:(change (zlen (@nil Z)) with 0; rewrite Z.add_0_r; exact Hused) Hfrom Hfc).
Qed.

(** From S at the end of the input (x.have = 0, eof set), nothing delivered: the copy loop's end arm. *)
Lemma grA_s_end : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 : list byte) (w112 : word) (j136 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_error <= cr_of FGz_read -> (lvs + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frS j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz Bf) x4 (wz len0) x6
                 (wz (A + 16)) x8 x9 (wz SHB) x11 t3 t4 t5 t6) F (wz GRDA_S) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> grBA m g [] -> gz_used g <= gz_used g0 -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel gfuel g len0 []) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6
         j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He HBA
         Hused Hfrom Hfc.
  eapply (grA_setup crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6
            j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc cf _ _ Hinv FR HM' HA HBA).
  intros m1 k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x9' t3' t4' t5' t6' c1
         Hinv1 FR1 HBA1 HA1.
  exact (grA_arm_end gfuel crs lvs Σ' PM' mo' g st m1 [] len0 k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1' a2'
           a3' a4' a5' a6' a7' x2' x4' x9' t3' t4' t5' t6' F fc c1 Hbc Hbl Hinv1 FR1 HM' HFD HA1 Eh0 He Hlen0
           ltac:(change (zlen (@nil Z)) with 0; clear - Hlen0; lia) HBA1
           ltac:(change (zlen (@nil Z)) with 0; rewrite Z.add_0_r; exact Hused) Hfrom Hfc).
Qed.

(** From S with the handle [set_past 1 (set_skip14 0 g)] in the head (written from [g]'s at [m]), out empty at the
    end of the input: the copy loop (PGzgetsOkA's [gA_past_m0], here). *)
Lemma grA_past_s : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m m1 : mem) nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
    (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 : list byte) (w112 : word) (j136 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (c1 : config),
  crs + cr_of FGz_error <= cr_of FGz_read -> (lvs + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp ->
  rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat ->
  munch [(A, A + 136)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
  rw_cells asegs m1 A
    (gunA_hd 0 nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g)
             (g_junk g) how (g_again g) start eof 1 (g_level g) (g_strategy g) rst 0 (g_err g) (msg_addr addr g)
             (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  rw_cells asegs m1 (usp + -272) (frS j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz Bf) x4 (wz len0) x6
                 (wz (A + 16)) x8 x9 (wz SHB) x11 t3 t4 t5 t6) F (wz GRDA_S) fc None m1 (seg_rom asegs))) c1 ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> gz_used g <= gz_used g0 -> grFrom g -> grBA m g [] -> frm0 fc ->
  implMA (gz_read_loop gops gfuel gfuel (set_past 1 (set_skip14 0 g)) len0 []) st
    (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') c1.
Proof.
  intros crs lvs Σ' PM' mo' g st m m1 nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6
         j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc c1
         Hbc Hbl Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1 GH1 FR1 HM' HFD HA1 Eh0 He Hused Hfrom HBA
         Hfc.
  pose proof Hinv as (_ & _ & Hgf & Her & Hm & _).
  pose proof Hgf as [_ Hok]. destruct (Hok g eq_refl) as (Hgok & _ & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  assert (Hok1 : gz_ok (set_past 1 (set_skip14 0 g))) by (apply sk_past_ok; apply sk_skip14_ok; [exact Hgok| lia]).
  assert (Hinv1 : grI crs lvs Σ' st m1 (set_past 1 (set_skip14 0 g))).
  { eapply (grK_head_move crs lvs Σ' st m m1 g (set_past 1 (set_skip14 0 g)) nxt nxt inp outp start skip 0 ni no ti to
              how eof past 1 rst ao pad0 pad1 p1 p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1);
      [ | | reflexivity ..| exact Hok1| ].
    - change (msg_addr addr (set_past 1 (set_skip14 0 g))) with (msg_addr addr g).
      cbn [set_past set_skip14 set_skip set_seek g_x g_fd g_path g_size g_want g_direct g_junk g_again g_level
           g_strategy g_err x_have x_pos].
      rewrite Eh0. exact GH1.
    - apply (sk_past_fields addr (set_skip14 0 g) inp outp nxt start 0 ni no how eof past rst ao); [| exact Hm].
      exact (sk_skip14_fields addr g 0 inp outp nxt start skip ni no how eof past rst ao Hfields).
    - apply sk_past_er. apply sk_skip14_er. exact Her. }
  assert (HBA1 : grBA m1 (set_past 1 (set_skip14 0 g)) []).
  { apply (grK_ba_head crs lvs Σ' st m m1 g (set_past 1 (set_skip14 0 g)) [] Hinv); [| intros _; exact Eh0| exact HBA].
    eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [clear - Hx; lia| exact I]. }
  assert (Hused1 : gz_used (set_past 1 (set_skip14 0 g)) <= gz_used g0).
  { rewrite (gz_used_ok _ Hok1). rewrite (gz_used_ok g Hgok) in Hused.
    cbn [set_past set_skip14 set_skip set_seek g_x x_pos g_skip]. clear - Hused Ok16. lia. }
  exact (grA_s_end crs lvs Σ' PM' mo' (set_past 1 (set_skip14 0 g)) st m1 xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4
           x6 x8 x9 x11 t3 t4 t5 t6 j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc c1 Hbc Hbl
           Hinv1 FR1 HM' HFD HA1 Eh0 He HBA1 Hused1 Hfrom Hfc).
Qed.

(** The skip loop's register file (PGz_readAW1's [grA_lr], at [len0]). *)
Local Notation gLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) (wz ((A + 144) ≫ 3 + SHB)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz (A ≫ 3 + SHB)) (wz Bf) (wz ((A + 112) ≫ 3 + SHB)) (wz len0) (wz ((A + 8) ≫ 3 + SHB)) (wz (A + 16))
       (wz (A + 112)) (wz ((A + 88) ≫ 3 + SHB)) (wz SHB) (wz ((A + 16) ≫ 3 + SHB)) t3 t4 t5 t6).

(** What gz_read does after its pending skip: 0 on its failure, else the copy loop. *)
Local Notation KS :=
  (fun (r : G * Z) (s' : St) (c' : config) =>
     if snd r =? -1 then implMA (mret (fst r, @nil Z)) s' grQ c'
     else implMA (gz_read_loop gops gfuel gfuel (fst r) len0 []) s'
            (fun x s'' c'' => implMA (mret (pr_fin14 x)) s'' grQ c'') c').

(** The skip loop's head (L) with nothing pending at the end of the input (x.have = 0, eof set), any fuel: skip :=
    0, past := 1 and S; inside a gzip member with no error yet, gz_error first, by its contract (PGzgetsOkA's
    [gA_loop_eof], here). *)
Lemma grA_sk_eof : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  crs + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_error + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> gz_used g <= gz_used g0 -> grFrom g -> grBA m g [] -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st KS cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136 xra t0 t1 t2 a0 a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He Hused Hfrom HBA Hfc.
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frL in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof.
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _).
  pose proof Ok18 as Ok18i. unfold in_int in Ok18i.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Heof1 : g_eof g = 1) by (destruct Heof as [E|E]; [exfalso; exact (He E)| exact E]).
  assert (Heofr : - 2 ^ 31 <= g_eof g < 2 ^ 31) by (clear - Heof1; lia).
  assert (Hhowr : - 2 ^ 31 <= g_how g < 2 ^ 31) by (clear - Ehow; unfold LOOK, GZIP in Ehow; lia).
  assert (Hbe : crs + cr_of FGz_error <= cr_of FGz_read) by (clear - Hbc Hc1; lia).
  assert (Hble : (lvs + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hbl; lia).
  rewrite Eh0 in GH.
  pose proof Hzs as Hzs0. rewrite Eain in Hzs0. unfold GZ_OFF_STRM in Hzs0.
  (* no gz_error to raise: skip := 0, past := 1, S *)
  assert (GO : (g_how g <> GZIP \/ g_err g <> 0) ->
               implMA (gret gops g) st (fun g' s' c' => KS (set_past 1 (set_skip14 0 g'), 0) s' c') cf).
  { intros Hne. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (grA_wl_eof_go RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact Hzs0 | exact He
              | exact Hne | exact MI | exact Heofr | exact Hhowr | exact Ok18i | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HS & HA1). clear HA1x.
    destruct HS as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x4' & x6' & x8' &
                    x9' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 &
                    k88 & k96 & k104 & v112 & k136 & -> & FR1 & ST1 & (GH1 & _) & MU1 & WM1 & MI1).
    apply (implMA_retF nstep). cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
    exact (grA_past_s crs lvs Σ' PM' mo' g st m m1 nxt inp outp start skip ni no ti to (g_how g) (g_eof g) past rst ao
             pad0 pad1 p1 p2 xra' t0' t1' t2' x1' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x6' x8' x9' x11' t3' t4' t5' t6'
             k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 k96 k104 v112 k136 F fc c1 Hbe Hble Hinv STKf Hzs Hfields
             Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1 GH1 FR1 HM' HFD HA1 Eh0 He Hused Hfrom HBA Hfc). }
  eapply skA_eof; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Eh0 | exact He
                            | exact Eain].
  cbv beta.
  destruct (Z.eqb_spec (g_how g) GZIP) as [Ehg|Nhg]; cbn [andb]; [| exact (GO (or_introl Nhg))].
  destruct (Z.eqb_spec (g_err g) Z_OK) as [Ee0|Nee]; [| exact (GO (or_intror Nee))].
  clear GO.
  (* gz_error(state, Z_BUF_ERROR, "unexpected end of file"), which returns to PAST *)
  rewrite Ehg in GH. rewrite Ee0 in GH.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (grA_wl_eof_err RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
            | exact ART' | exact INA | exact FR | exact GH | exact Hzs0 | exact He | exact MI | exact Heofr | lia
            | exact 0]. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ' _ _ c2 HA2x) as (ms2 & (a3' & a4' & a5' & a6' & a7' & ->) & HA2).
  clear HA2x.
  eapply (grK_err crs lvs Σ' PM' mo' g st m [] GRDA_PAST t0 t1 t2 (wz A) (wz ((A + 144) ≫ 3 + SHB)) a3' a4' a5' a6' a7'
            (wz (A ≫ 3 + SHB)) (wz Bf) (wz ((A + 112) ≫ 3 + SHB)) (wz len0) (wz ((A + 8) ≫ 3 + SHB)) (wz (A + 16))
            (wz (A + 112)) (wz ((A + 88) ≫ 3 + SHB)) (wz SHB) (wz ((A + 16) ≫ 3 + SHB)) t3 t4 t5 t6 F fc c2 _ Hbe Hble
            Hinv HBA HM' HFD Hfc Eh0 Heof1 Ehg ltac:(unfold GRDA_PAST; lia) ltac:(unfold GRDA_PAST; reflexivity) HA2).
  intros e' mg st2 m2 Σ2 F2 fc2 cf2 v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 He' Hinv2 HBA2 KAB Hfc2 STK2 MI2 HA3.
  cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
  assert (FR2 : rw_cells asegs m2 (usp + -272) (frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq. apply KAB. clear - Hyq. lia. }
  pose proof (stk_of_rw_cells asegs _ _ _ FR2) as STKf2. unfold grA_frL in STKf2.
  cbn [app cells_size csize Nat.add] in STKf2. replace (usp + -272 + Z.of_nat 272) with usp in STKf2 by lia.
  pose proof Hinv2 as (Henv2 & _ & Hgf2 & _ & Hm2 & _ & _ & ART2 & _ & SP2 & _).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  destruct (grK_rel st2 m2 (PDecomp.pd_ge g 0 e' mg) Hgf2 Hm2) as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 &
    ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 & pad02 & pad12 & p12 & p22 & GHb & Hzsb & Hfieldsb & Hmemb &
    Hzb & Hdisjb & Hrngb & Hfileb & Hgokb & L16b & _ & _ & _ & _).
  change (x_have (g_x (PDecomp.pd_ge g 0 e' mg))) with 0 in GHb.
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { pose proof Henv2 as (_ & _ & Hlive2 & _). inversion Hlive2 as [|? ? H _]. cbn [fst snd] in H.
    rewrite <- Hfileb in H. exact H. }
  (* PAST: skip := 0, past := 1, S *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true HA3).
  { intros ms <-. eapply (grA_wpast RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
            | exact ART2 | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact MI2 | lia | exact 0]. }
  intros c3 HA3x.
  destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HS & HA4). clear HA3x.
  destruct HS as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3'' & a4'' & a5'' & a6'' & a7'' & x2' & x4' & x6' & x8' &
                  x9' & x11' & t3' & t4' & t5' & t6' & m3 & k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 &
                  k88 & k96 & k104 & v112 & k136 & -> & FR3 & ST3 & GH3 & MU3 & WM3 & MI3).
  exact (grA_past_s (crs + cr_of FGz_error) (lvs + lv_of FGz_error)%nat Σ2 (fun _ => True) (cfg_model cf2)
           (PDecomp.pd_ge g 0 e' mg) st2 m2 m3 nxt2 inp2 outp2 start2 skip2 ni2 no2 ti2 to2 how2 eof2 past2 rst2 ao2
           pad02 pad12 p12 p22 xra' t0' t1' t2' x1' a0' a1' a2' a3'' a4'' a5'' a6'' a7'' x2' x4' x6' x8' x9' x11' t3' t4'
           t5' t6' k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 k96 k104 v112 k136 F2 fc2 c3 Hbc Hbl Hinv2 STKf2 Hzsb
           Hfieldsb Hmemb Hzb Hdisjb Hrngb Hfileb L16b MU3 WM3 MI3 GH3 FR3 mat_stable_true fdfs_only_true HA4 eq_refl He
           Hused Hfrom HBA2 Hfc2).
Qed.

(** The skip loop's head (L) with nothing in out and a skip pending, any fuel: at the end of the input
    [grA_sk_eof]; else gz_fetch by its contract, which (on the empty file) leaves out empty: -1 returns 0, 0 is L
    again at the end of the input (PGzgetsOkA's [gA_loop0], here). *)
Lemma grA_sk0 : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_skip g <> 0 -> gz_used g <= gz_used g0 -> grFrom g -> grBA m g [] -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st KS cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136 xra t0 t1 t2 a0 a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 Hsk Hused Hfrom HBA Hfc.
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
  2: { assert (Hbce : crs + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read) by (clear - Hbc Hc0; lia).
       assert (Hble : (lvs + lv_of FGz_error + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hbl; lia).
       exact (grA_sk_eof n crs lvs Σ' PM' mo' g st m j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136 xra
                t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf Hbce Hble Hinv FR HM' HFD HA Eh0 He Hused Hfrom HBA
                Hfc). }
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & Hfile & _ & _ & Ehw & Eef & _ & _).
  subst how eof.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hbcf : crs + cr_of FGz_fetch <= cr_of FGz_read) by (clear - Hbc Hc1; lia).
  assert (Hblf : (lvs + lv_of FGz_fetch <= lv_of FGz_read)%nat) by (clear - Hbl; lia).
  rewrite Eh0, He0 in GH.
  eapply skA_fetch; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Eh0
                              | (left; exact He0)].
  (* to gz_fetch's call *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (grA_wl_tofetch RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
            | exact ART' | exact INA | exact FR | exact GH | exact MI | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & a2' & a3' & a4' & a5' & a6' & a7' & ->) & HA1).
  clear HA1x.
  eapply (grK_fcall crs lvs Σ' PM' mo' st m g (wz GRDA_RF1) t0 t1 t2 (wz A) (wz ((A + 144) ≫ 3 + SHB))
            a1' a2' a3' a4' a5' a6' a7' (wz (A ≫ 3 + SHB)) (wz Bf) (wz ((A + 112) ≫ 3 + SHB)) (wz len0)
            (wz ((A + 8) ≫ 3 + SHB)) (wz (A + 16)) (wz (A + 112)) (wz ((A + 88) ≫ 3 + SHB)) (wz SHB)
            (wz ((A + 16) ≫ 3 + SHB)) t3 t4 t5 t6 F fc c1 _ Hbcf Hblf Hinv HM' HFD Eh0 Hfc HA1).
  intros [g1 r1] st2 cf2 Σ2 HC FRS2 CR2 SP2 VS2 LV2 LK2. cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]] [Heofr _]].
  cbn [fst snd] in Ee0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1, Heofr, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite grK_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GRDA_RF1; lia).
  rewrite gzw_wz in Ee0. subst e0.
  assert (FR2 : rw_cells asegs m2 (usp + -272) (frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st2 m m2 (wz (usp + -272)) ERRNO_IV yq Hfr2); [rewrite grK_sp'; lia| apply grK_out_errno; lia]. }
  pose proof (stk_of_rw_cells asegs _ _ _ FR2) as STKf2. unfold grA_frL in STKf2.
  cbn [app cells_size csize Nat.add] in STKf2. replace (usp + -272 + Z.of_nat 272) with usp in STKf2 by lia.
  pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
  destruct (grK_ba_call crs lvs Σ' st st2 m m2 g g1 [] Hinv Hfr2 P4 HBA) as (Hfr02 & Hclb & HBA2).
  assert (Hused1 : gz_used g1 <= gz_used g0) by (rewrite (same_pos_used g g1 Hpos1); exact Hused).
  assert (Hfrom1 : grFrom g1) by (split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)]).
  assert (Eh1 : x_have (g_x g1) = 0) by (rewrite P4; exact Eh0).
  assert (Hinv2 : grI (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch) Σ2 st2 m2 g1).
  { exact (conj Henv2 (conj Hfr02 (conj Hgf2 (conj Her1 (conj Hm1 (conj Hrok1 (conj Hclb (conj ART2
             (conj FRS2 (conj SP2 (conj VS2 (conj CR2 (conj LV2 LK2))))))))))))). }
  destruct (grK_rel st2 m2 g1 Hgf2 Hm1) as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 &
    past2 & rst2 & ao2 & pad02 & pad12 & p12 & p22 & GHb & _ & _ & _ & _ & _ & _ & Hfileb & Hgokb & _ & _ & _ & _ & Eskb).
  subst skip2.
  rewrite Eh1 in GHb.
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { pose proof Henv2 as (_ & _ & Hlive2 & _). inversion Hlive2 as [|? ? H _]. cbn [fst snd] in H.
    rewrite <- Hfileb in H. exact H. }
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  pose proof Hgokb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hskr & _).
  assert (Hskr1 : 0 < g_skip g1 < 2 ^ 63) by (clear - Hskr P3 Hsk; lia).
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: L again, now at the end of the input *)
    replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity.
    replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite P3; exact Hsk).
    cbv iota.
    assert (Heof1 : g_eof g1 <> 0) by (rewrite (Heofr eq_refl); lia).
    assert (Hbc2 : crs + cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read) by exact Hbc.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-. eapply (grA_wf1_more RT AF) with (P := fun m' => m' = m2);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact ART2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | reflexivity | exact MI2 | exact Hskr1
              | (intros [N _]; discriminate N) | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HL & HA3). clear HA3x.
    destruct HL as (xra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & t33 & t43 & t53 & t63 & m3 &
                    k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 & k88 & v96 & v104 & v112 & v136 & -> &
                    FR3 & ST3 & -> & MU3 & WM3 & MI3).
    exact (grA_sk_eof n (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) g1 st2 m2
             k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 v96 v104 v112 v136 xra3 t03 t13 t23 a03 a13 a23 a33 a43 a53
             a63 a73 t33 t43 t53 t63 FF2 fc2 c3 Hbc2 Hbl Hinv2 FR3 mat_stable_true fdfs_only_true HA3 Eh1 Heof1 Hused1
             Hfrom1 HBA2 Hfc2).
  - (* -1 with nothing pending: 0 *)
    replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite Eh1; reflexivity).
    cbv iota. cbn [fst snd]. replace (-1 =? -1) with true by reflexivity. cbv iota.
    assert (Hcx : crs + cr_of FGz_fetch <= cr_of FGz_read) by exact Hbcf.
    eapply (grK_exit (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m2 g1 g1
              [] [] (fun _ => True) FF2 fc2 _ cf2 Hcx Hblf Hinv2 STKf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HC')).
    + intros ms <-. eapply (grA_wf1_fail RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact ART2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact MI2 | lia | exact 0].
    + intros x _. exact I.
    + intros m' MU' WM'. apply (ART_of_munch RT AF Σ2 m2 m' [] lo ART2 LOW2 MU' WM'). apply wclient_nil.
    + intros m' _ MU' WM' MI'.
      assert (KEEP : keeps asegs (fp_of addr (owned (Some g1))) m2 m').
      { apply (disj_all_keeps asegs [] _ m2 m' MU' WM'). unfold disj_all. apply Forall_forall. intros iv _.
        cbv beta. cbn [disjoint_from]. exact I. }
      exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st2 st2 m2 m' _ g1 Hgf2
               (proj1 (pf_api_read g1 Her1 Hm1 g1 eq_refl)) KEEP).
    + exact Her1.
    + exact Hm1.
    + exact Hrok1.
    + reflexivity.
    + change (zlen (@nil Z)) with 0. rewrite Z.add_0_r. exact Hused1.
    + change (zlen (@nil Z)) with 0. clear - Hlen0. lia.
    + exact Hfrom1.
    + intros m' MU' WM'.
      exact (grK_ba_out m2 m' g1 [] [] HBA2 ltac:(change (zlen (@nil Z)) with 0; clear - Hlen0; lia) MU' WM'
               (fun _ => I)).
    + exact Hfc2.
Qed.

(** gz_skip's loop from L with a skip pending, any fuel: bytes in out are skipped (then S and the copy loop, or L
    again with nothing in out: [grA_sk0]); nothing in out: [grA_sk0] (PGzgetsOkA's [gA_loop], here). *)
Lemma grA_sk : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m (seg_rom asegs))) cf ->
  g_skip g <> 0 -> gz_used g <= gz_used g0 -> grFrom g -> grBA m g [] -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st KS cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136 xra t0 t1 t2 a0 a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf Hb1 Hb2 Hb3 Hb4 Hinv FR HM' HFD HA Hsk Hused Hfrom HBA Hfc.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Nh0].
  { exact (grA_sk0 n crs lvs Σ' PM' mo' g st m j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136 xra t0 t1
             t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf Hb1 Hb3 Hinv FR HM' HFD HA Eh0 Hsk Hused Hfrom HBA Hfc). }
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  assert (Hb : hb = true).
  { destruct (Bool.bool_dec hb true) as [E|E]; [exact E|]. exfalso. apply Bool.not_true_is_false in E.
    unfold grBA in HBA. rewrite E in HBA. exact (Nh0 (proj1 HBA)). }
  destruct (HbE Hb) as (_ & _ & _ & _ & _ & _ & HU).
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frL in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof skip.
  pose proof Hgok as (Ok1 & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hh0 : 0 <= x_have (g_x g)) by (clear - Ok1; lia).
  assert (Hs0 : 0 <= g_skip g) by (clear - Ok16; lia).
  assert (Hh31 : x_have (g_x g) < 2 ^ 31) by (clear - Ok1; lia).
  assert (Hs63 : g_skip g < 2 ^ 63) by (clear - Ok16; lia).
  assert (Hbl1 : crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read) by (clear - Hb1 Hc1; lia).
  assert (Hbl3 : (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hb3; lia).
  destruct (sk_k_range g Nh0 Hsk Hh0 Hs0) as [Hk1 Hk2].
  pose proof (gz_used_ok g Hgok) as Eu.
  assert (Hpk : x_pos (g_x g) + sk_k g <= POS_MAX) by (clear - Hk2 Eu Hused HU Hlen0; lia).
  assert (Hok' : gz_ok (gz_skip_have g))
    by (apply sk_have_ok; [exact Hgok| exact Her| exact Hm| exact Nh0| exact Hsk| exact Hpk]).
  assert (Her' : gz_er (Some (gz_skip_have g)))
    by (apply sk_have_er; [exact Her| exact Hm| exact Nh0| exact Hsk| exact Hh0| exact Hs0]).
  assert (Hf' : gz_fields addr (gz_skip_have g) inp outp (nxt + sk_k g) start (g_skip g - sk_k g) ni no (g_how g)
                  (g_eof g) past rst ao)
    by exact (sk_have_fields addr g inp outp nxt start (g_skip g) ni no (g_how g) (g_eof g) past rst ao Hfields Hm Nh0
                Hsk Hh0 Hs0).
  assert (Hfrom' : grFrom (gz_skip_have g)).
  { split; [exact (proj1 Hfrom)|]. change (x_pos (g_x g0) <= x_pos (g_x g) + sk_k g). pose proof (proj2 Hfrom) as Hp.
    clear - Hp Hk1. lia. }
  assert (Hused' : gz_used (gz_skip_have g) <= gz_used g0)
    by (rewrite (sk_have_used g Hgok Nh0 Hsk); exact Hused).
  (* the invariant for gz_skip_have's handle, from the head the walks leave after a step over [k] bytes *)
  assert (HMV : forall (m1 : mem) k hv' sk', sk_k g = k -> x_have (g_x g) - k = hv' -> g_skip g - k = sk' ->
            munch [(A, A + 136)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
            rw_cells asegs m1 A
              (gunA_hd hv' (nxt + k) (x_pos (g_x g) + k) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
                 inp outp (g_direct g) (g_junk g) (g_how g) (g_again g) start (g_eof g) past (g_level g) (g_strategy g)
                 rst sk' (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
            grI crs lvs Σ' st m1 (gz_skip_have g) /\ grBA m1 (gz_skip_have g) []).
  { intros m1 k hv' sk' Ek Ehv Esk' MU1 WM1 MI1 GH1. subst k hv' sk'. split.
    - eapply (grK_head_move crs lvs Σ' st m m1 g (gz_skip_have g) nxt (nxt + sk_k g) inp outp start (g_skip g)
                (g_skip g - sk_k g) ni no ti to (g_how g) (g_eof g) past past rst ao pad0 pad1 p1 p2 Hinv STKf Hzs Hfields
                Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1);
        [exact GH1| exact Hf'| reflexivity ..| exact Hok'| exact Her'].
    - apply (grK_ba_head crs lvs Σ' st m m1 g (gz_skip_have g) [] Hinv); [| | exact HBA].
      + eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
        split; [clear - Hx; lia| exact I].
      + intros Hbf. rewrite Hb in Hbf. discriminate Hbf. }
  eapply skA_have; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Nh0].
  - (* nothing left to skip: S, then the copy loop *)
    intros E0. change (g_skip g - sk_k g = 0) in E0. cbv beta. cbn [fst snd].
    replace (0 =? -1) with false by reflexivity. cbv iota.
    destruct (Z_lt_le_dec (g_skip g) (x_have (g_x g))) as [Hlt|Hge].
    + assert (Hr1 : 0 < g_skip g < x_have (g_x g)) by (clear - Hlt Hs0 Hsk; lia).
      assert (Ek : sk_k g = g_skip g) by (clear - E0; lia).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. eapply (grA_wl_part RT AF);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
                | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | exact Hr1
                | exact Hh31 | lia | exact 0]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HS & HA1). clear HA1x.
      destruct HS as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x4' & x6' & x8' &
                      x9' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 &
                      k88 & k96 & k104 & v112 & k136 & -> & FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
      destruct (HMV m1 (g_skip g) (x_have (g_x g) - g_skip g) 0 Ek eq_refl (Z.sub_diag _) MU1 WM1 MI1 GH1)
        as [Hinv1 HBA1].
      exact (grA_s_loop crs lvs Σ' PM' mo' (gz_skip_have g) st m1 xra' t0' t1' t2' x1' a0' a1' a2' a3' a4' a5' a6' a7'
               x2' x4' x6' x8' x9' x11' t3' t4' t5' t6' k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 k96 k104 v112 k136 F
               fc c1 Hbl1 Hb2 Hbl3 Hb4 Hinv1 FR1 HM' HFD HA1 HBA1 Hused' Hfrom' Hfc).
    + assert (Eeq : g_skip g = x_have (g_x g)) by (clear - E0 Hge Hk1; lia).
      assert (Hr1 : 0 < x_have (g_x g) < 2 ^ 31) by (clear - Hh0 Nh0 Hh31; lia).
      assert (Ek : sk_k g = x_have (g_x g)) by (clear - E0 Eeq; lia).
      rewrite Eeq in GH.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. eapply (grA_wl_done RT AF);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
                | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | exact Hr1
                | lia | exact 0]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HS & HA1). clear HA1x.
      destruct HS as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x4' & x6' & x8' &
                      x9' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 &
                      k88 & k96 & k104 & v112 & k136 & -> & FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
      assert (Esk0 : g_skip g - x_have (g_x g) = 0) by (clear - Eeq; lia).
      destruct (HMV m1 (x_have (g_x g)) 0 0 Ek (Z.sub_diag _) Esk0 MU1 WM1 MI1 GH1) as [Hinv1 HBA1].
      exact (grA_s_loop crs lvs Σ' PM' mo' (gz_skip_have g) st m1 xra' t0' t1' t2' x1' a0' a1' a2' a3' a4' a5' a6' a7'
               x2' x4' x6' x8' x9' x11' t3' t4' t5' t6' k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 k96 k104 v112 k136 F
               fc c1 Hbl1 Hb2 Hbl3 Hb4 Hinv1 FR1 HM' HFD HA1 HBA1 Hused' Hfrom' Hfc).
  - (* some left: all of out skipped, L again with nothing in out *)
    intros N0. change (g_skip g - sk_k g <> 0) in N0.
    assert (Ek : sk_k g = x_have (g_x g)).
    { unfold sk_k in *. destruct (Z.gtb_spec (x_have (g_x g)) (g_skip g)); lia. }
    assert (Hr1 : 0 < x_have (g_x g) < g_skip g) by (clear - N0 Ek Hk1 Hk2; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (grA_wl_more RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | exact Hr1
              | exact Hh31 | exact Hs63 | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (xra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
                    k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 & k88 & v96 & v104 & v112 & v136 & -> &
                    FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
    destruct (HMV m1 (x_have (g_x g)) 0 (g_skip g - x_have (g_x g)) Ek (Z.sub_diag _) eq_refl MU1 WM1 MI1 GH1)
      as [Hinv1 HBA1].
    assert (Eh1 : x_have (g_x (gz_skip_have g)) = 0)
      by (change (x_have (g_x g) - sk_k g = 0); clear - Ek; lia).
    exact (grA_sk0 n crs lvs Σ' PM' mo' (gz_skip_have g) st m1 k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 v96 v104
             v112 v136 xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F fc c1 Hb1 Hb3 Hinv1 FR1 HM' HFD
             HA1 Eh1 N0 Hused' Hfrom' HBA1 Hfc).
Qed.

(** At the entry, after writes inside gz_read's own frame only: the invariant, nothing spent. *)
Lemma grA_entry_inv : forall m1, munch [(usp - 272, usp)] mE m1 -> wmono asegs mE m1 -> mem_inv asegs m1 ->
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE ->
  grI 0 0 Σ sE m1 g0.
Proof.
  intros m1 MU WM MI1 Hgf Her Hrok.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Hheap _ _ _ _ _ _ _ HenvE0) as Hbelow.
  assert (Henv1 : env c sE m1 (owned (Some g0)) (wz (usp + -272)) tp lo).
  { apply (Lpush c sE mE m1 (owned (Some g0)) sp (wz (usp + -272)) tp lo HenvE0); [rewrite grK_sp'; lia| | exact WM| exact MI1].
    eapply munch_weaken; [| exact MU]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  pose proof (Lloc c sE mE m1 sp [] (usp - 272) MU WM ltac:(do 3 eexists; split; [exact HenvE0| lia])) as Fr1.
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g0))) mE m1).
  { apply (disj_all_keeps asegs _ _ mE m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hbelow).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri sE sE mE m1 _ g0 Hgf
                (proj1 (pf_api_read g0 Her Hm0 g0 eq_refl)) KEEP) as Hgf1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU WM).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  assert (Hclc : hb = true -> client c sE sp Bf len0)
    by (intros Hb; destruct (HbE Hb) as (_ & _ & C & _); exact C).
  refine (conj _ (conj (Lmono c sE sE mE m1 sp sp [] X Fr1 ltac:(lia) (fun x _ => I))
            (conj Hgf1 (conj Her (conj Hm0 (conj Hrok (conj Hclc (conj ART1 (conj eq_refl (conj eq_refl (conj eq_refl
            (conj _ (conj _ (live_keep_refl _ _ _)))))))))))))).
  - split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
  - lia.
  - lia.
Qed.

(** From gz_read's entry with [len0 > 0]: no skip pending, the set-up and the copy loop; a skip pending, gz_skip's
    loop. *)
Lemma grA_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE ->
  (hb = true -> exists bs : list byte, Z.of_nat (length bs) = len0 /\ u8arr asegs mE Bf bs) ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                              s9 s10 s11 t3 t4 t5 t6 F fc GRDA mE)) cf ->
  implMA (gz_read gops gfuel g0 len0) sE grQ cf.
Proof.
  intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hgf Her Hrok Hbuf HA.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof HenvE as (HenvE0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HcallE as (ST0 & _).
  pose proof Hlaws as (Lmi & _).
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  destruct (grK_rel sE mE g0 Hgf Hm0) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst &
    ao & pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & _ & Hgok & _ & Ehw & Eef & Eps & Esk).
  subst how eof past skip.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  assert (INA : In (A, 248) (rt_live RT Σ)).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (af_client_consts RT AF Σ mE HartE) as CC.
  assert (BFD : hb = true -> Bf + len0 <= usp - 272 \/ usp <= Bf).
  { intros Hb. destruct (HbE Hb) as (_ & _ & _ & HhomeE & _).
    destruct (HhomeE ltac:(lia)) as [(p & k & Hin & H1 & H2)|Hs].
    - pose proof (af_live_range RT AF Σ mE p k HartE (Hcl _ Hin)) as (_ & H3 & _). left. first [lia | ul].
    - right. lia. }
  assert (Hb1 : 0 + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read) by (clear - Hc1 Hc3; lia).
  assert (Hb2 : 0 + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read) by (clear - Hc4; lia).
  assert (Hb3 : (0 + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hl3; lia).
  assert (Hb4 : (0 + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hl4; lia).
  assert (HbS : 0 + cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read) by (clear - Hc3; lia).
  assert (HbSl : (0 + lv_of FGz_fetch + lv_of FGz_error + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hl3; lia).
  (* the caller's buffer after the frame's stores, nothing delivered *)
  assert (HBAE : forall m1 : mem, munch [(usp - 272, usp)] mE m1 -> wmono asegs mE m1 -> grBA m1 g0 []).
  { intros m1 MU1 WM1. unfold grBA. destruct (Bool.bool_dec hb true) as [Hb|Hb].
    - rewrite Hb. destruct (Hbuf Hb) as (bs & Hbl & Hbu). destruct (HbE Hb) as (HBf0 & HBfh & _).
      exists bs. split; [| split].
      + cbn [gz_bytes map]. unfold u8arr, bytes_at, wr_at. cbn [length Z.of_nat].
        repeat split; try lia; intros; cbn in *; lia.
      + change (zlen (@nil Z)) with 0. lia.
      + replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia).
        eapply u8arr_transport; [exact Hbu| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [| exact I].
        rewrite Hbl. exact (BFD Hb).
    - apply Bool.not_true_is_false in Hb. rewrite Hb. split; [exact (Hh0E Hb)| reflexivity]. }
  eapply grm14_read; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs
                               | (clear - Hlen0; lia)].
  destruct (Z.eq_dec (g_skip g0) 0) as [Es0|Es].
  - (* no skip pending: the set-up and the copy loop *)
    eapply skA_pending0; try first [exact gret_mret | exact Es0]. cbv beta. cbn [fst snd].
    replace (0 =? -1) with false by reflexivity. cbv iota.
    rewrite Es0 in GH.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-. eapply (grA_wnoskip RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact HartE | exact LOW | exact INA | exact ST0 | exact CC | exact GH | exact MI | exact Hlen0
              | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & HS & HA1). clear HA1x.
    destruct HS as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x4' & x6' & x8' &
                    x9' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 &
                    k88 & k96 & k104 & v112 & k136 & -> & FR1 & ST1 & _ & MU1 & WM1 & MI1).
    pose proof (grA_entry_inv m1 MU1 WM1 MI1 Hgf Her Hrok) as Hinv1.
    exact (grA_s_loop 0 0%nat Σ PMc mo0 g0 sE m1 xra' t0' t1' t2' x1' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x6' x8' x9'
             x11' t3' t4' t5' t6' k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 k96 k104 v112 k136 F fc c1 Hb1 Hb2 Hb3 Hb4
             Hinv1 FR1 Hms Hfd HA1 (HBAE m1 MU1 WM1) (Z.le_refl _) (conj eq_refl (Z.le_refl _)) Hfc).
  - (* a skip pending: gz_skip's loop *)
    eapply skA_pending; try first [exact gret_mret | exact gbind_mbind | exact Es].
    assert (Hsk63 : 0 < g_skip g0 < 2 ^ 63) by (clear - Ok16 Es; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-. eapply (grA_wskip RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact HartE | exact LOW | exact INA | exact ST0 | exact CC | exact GH | exact MI | exact Hlen0
              | exact Hsk63 | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (xra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
                    k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 & k88 & v96 & v104 & v112 & v136 & -> &
                    FR1 & ST1 & _ & MU1 & WM1 & MI1).
    pose proof (grA_entry_inv m1 MU1 WM1 MI1 Hgf Her Hrok) as Hinv1.
    exact (grA_sk gfuel 0 0%nat Σ PMc mo0 g0 sE m1 k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 v96 v104 v112 v136 xra'
             t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F fc c1 HbS Hb2 HbSl Hb4 Hinv1 FR1 Hms Hfd HA1 Es
             (Z.le_refl _) (conj eq_refl (Z.le_refl _)) (HBAE m1 MU1 WM1) Hfc).
Qed.

End Paths.

(** gz_read(state, buf, len) on gzio's ASan image (zlib 1.4), with the caller's buffer. *)
Theorem gz_read_okA :
  gz_read_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  unfold gz_read_stmtA, gz_contract_A, call_contract_A. intros g file Bf len Hlen Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as ([[Hf Ha0] [Hmode [Her Hrok]]] & Ha1 & Ha2 & Hbuf & Hhome & _).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] Hok].
  subst file a0 a1 a2.
  destruct (Hok g eq_refl) as (Hgok & HA0 & HA63).
  rewrite Hpc in HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  (* 1.4: errno's cell at any env at tp (law_errno_cellA) *)
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; clear; lia).
  assert (ECA : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0).
  { intros c0 s0' m0 O0 sp0 lo0 E0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp) as ([e0 Er0] & _).
    exists e0. rewrite ETP0 in Er0. exact Er0. }
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  destruct Hbuf as (HBf0 & HBf63 & Hcl & bs & Hbl & Hbu).
  destruct (Z.eq_dec len 0) as [E0|Hl0].
  - (* len = 0: the frame pushed and popped; 0 *)
    revert Hbl. subst len. intros Hbl.
    pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
    pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
    pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
    pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
    pose proof Hstk as (Hstk1 & _).
    pose proof Hres as (_ & _ & _ & Hc0 & Hc1 & Hc2 & Hc3 & _).
    set (usp := bv_unsigned sp) in *.
    assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
    assert (LOS : 0x7fff7f800000 <= lo) by ul.
    assert (LO272 : lo <= usp - 272) by ul.
    set (mo0 := cfg_model cf).
    pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
    eapply grm14_read0; try first [exact gret_mret].
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      first [eapply (grA_wlen0 RT AF) with (A := 8) | eapply (grA_wlen0 RT AF) | eapply grA_wlen0 with (A := 8)
            | eapply grA_wlen0];
        first [exact ST0 | exact MI | exact LO272 | exact USPH | exact LOS | reflexivity | lia | ul]. }
    intros c' HA'. exists Σ.
    split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & ST' & _).
    assert (MUo : munch ((lo, usp) :: fp_of addr (owned (Some g))) m m').
    { eapply munch_weaken; [| exact MU']. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
      split; [| exact I]. lia. }
    destruct (Lown c s m m' (owned (Some g)) sp tp lo Henv0 MUo WM' MI') as [Henv' Hfr'].
    assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
    { apply (disj_all_keeps asegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hssep).
      intros [xq yq] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
    split.
    + unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf|
        exact Hbd]]]]]|].
      split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|]. split; [apply keeps_nil|].
      cbn [fst snd].
      split; [reflexivity|].
      split; [split; [exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' _ g Hf
                               (proj1 (pf_api_read g Her Hmode g eq_refl)) KEEP)| split; [exact Her| exact Hrok]]|].
      split; [apply bytes_at_nil; lia|].
      split; [exact Hmode|].
      split; [lia|].
      split; [unfold zlen; cbn [length]; lia|].
      split; [| split; [reflexivity| split; [lia| exact (ECA _ _ _ _ _ _ Henv')]]].
      exists []. split; [cbn [length]; lia|]. apply grA_u8arr_nil. lia.
    + cbn [ms_mem]. split; [| split; [exact MI'| exact ST']].
      apply (ART_of_munch RT AF Σ m m' _ lo HART LOW MU' WM').
      apply wclient_cons; [| apply wclient_nil]. intros xq Hxq. left. ul.
  - (* len > 0 *)
    assert (Hl31 : 0 < len < 2 ^ 31) by (clear - Hlen Hl0; lia).
    assert (HU : gz_used g + len <= POS_MAX) by (pose proof (Hroom g eq_refl) as R0; unfold gz_used; lia).
    assert (HBsE : acc asegs m Bf len /\ rng_class RT Σ Bf len) by (inversion HBs as [|? ? HBs1 _]; apply HBs1; lia).
    eapply (grA_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Bf len Σ true);
      first [ exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
            | exact Hmode | exact HA0 | exact HA8 | exact HAlo | exact Hl31 | exact Hfd | exact Hms | exact Hfc
            | exact Hf | exact Her | exact Hrok | exact HA
            | (intros _; exact (conj HBf0 (conj HBf63 (conj Hcl (conj Hhome (conj (proj1 HBsE) (conj (proj2 HBsE) HU)))))))
            | (intros D; discriminate D)
            | (intros _; exists bs; exact (conj Hbl Hbu))
            | (clear - HBf0 HBf63 Hl31; lia)
            | (intros r s' m' a0' HR0; unfold grR0 in HR0;
               destruct HR0 as (E0 & Hg & He & Hrk & Hmd & Hu & Hz & Hfd' & Hp & Hbf & Hec);
               cbv beta; split; [exact E0|]; split; [exact (conj Hg (conj He Hrk))|]; split; [exact (proj1 Hbf)|];
               split; [exact Hmd|]; split; [lia|]; split; [exact Hz|]; split; [exact (proj2 Hbf)|];
               split; [exact Hfd'| split; [exact Hp| exact Hec]]) ].
Qed.

(** gz_read(state, buf, len) with nothing in out, on gzio's ASan image (zlib 1.4): no caller buffer facts. *)
Theorem gz_read0_okA :
  gz_read0_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  unfold gz_read0_stmtA, gz_contract_A, call_contract_A. intros g file Bf len Hlen Hh HBf.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as ([[Hf Ha0] [Hmode [Her Hrok]]] & Ha1 & Ha2 & _).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] Hok].
  subst file a0 a1 a2.
  destruct (Hok g eq_refl) as (Hgok & HA0 & HA63).
  rewrite Hpc in HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  (* 1.4: errno's cell at any env at tp (law_errno_cellA) *)
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; clear; lia).
  assert (ECA : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0).
  { intros c0 s0' m0 O0 sp0 lo0 E0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp) as ([e0 Er0] & _).
    exists e0. rewrite ETP0 in Er0. exact Er0. }
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  destruct (Z.eq_dec len 0) as [E0|Hl0].
  - (* len = 0: the frame pushed and popped; 0 *)
    subst len.
    pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
    pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
    pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
    pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
    pose proof Hstk as (Hstk1 & _).
    pose proof Hres as (_ & _ & _ & Hc0 & Hc1 & Hc2 & Hc3 & _).
    set (usp := bv_unsigned sp) in *.
    assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
    assert (LOS : 0x7fff7f800000 <= lo) by ul.
    assert (LO272 : lo <= usp - 272) by ul.
    set (mo0 := cfg_model cf).
    pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
    eapply grm14_read0; try first [exact gret_mret].
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      first [eapply (grA_wlen0 RT AF) with (A := 8) | eapply (grA_wlen0 RT AF) | eapply grA_wlen0 with (A := 8)
            | eapply grA_wlen0];
        first [exact ST0 | exact MI | exact LO272 | exact USPH | exact LOS | reflexivity | lia | ul]. }
    intros c' HA'. exists Σ.
    split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & ST' & _).
    assert (MUo : munch ((lo, usp) :: fp_of addr (owned (Some g))) m m').
    { eapply munch_weaken; [| exact MU']. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
      split; [| exact I]. lia. }
    destruct (Lown c s m m' (owned (Some g)) sp tp lo Henv0 MUo WM' MI') as [Henv' Hfr'].
    assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
    { apply (disj_all_keeps asegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hssep).
      intros [xq yq] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
    split.
    + unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf|
        exact Hbd]]]]]|].
      split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr' (Z.le_refl _) (fun _ _ => I))|]. split; [apply keeps_nil|].
      cbn [fst snd].
      split; [reflexivity|]. split; [reflexivity|].
      split; [split; [exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' _ g Hf
                               (proj1 (pf_api_read g Her Hmode g eq_refl)) KEEP)| split; [exact Her| exact Hrok]]|].
      split; [exact Hmode|].
      split; [lia|]. split; [reflexivity| split; [lia| exact (ECA _ _ _ _ _ _ Henv')]].
    + cbn [ms_mem]. split; [| split; [exact MI'| exact ST']].
      apply (ART_of_munch RT AF Σ m m' _ lo HART LOW MU' WM').
      apply wclient_cons; [| apply wclient_nil]. intros xq Hxq. left. ul.
  - (* len > 0 *)
    assert (Hl31 : 0 < len < 2 ^ 31) by (clear - Hlen Hl0; lia).
    eapply (grA_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Bf len Σ false);
      first [ exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
            | exact Hmode | exact HA0 | exact HA8 | exact HAlo | exact Hl31 | exact HBf | exact Hfd | exact Hms
            | exact Hfc | exact Hf | exact Her | exact Hrok | exact HA
            | (intros _; exact Hh)
            | (intros D; discriminate D)
            | (intros r s' m' a0' HR0; unfold grR0 in HR0;
               destruct HR0 as (E0 & Hg & He & Hrk & Hmd & Hu & Hz & Hfd' & Hp & Hbf & Hec);
               cbv beta; cbv iota in Hbf; rewrite Hbf in E0, Hu; change (zlen (@nil Z)) with 0 in E0, Hu;
               split; [exact E0|]; split; [exact Hbf|]; split; [exact (conj Hg (conj He Hrk))|];
               split; [exact Hmd|]; split; [lia|]; split; [exact Hfd'| split; [exact Hp| exact Hec]]) ].
Qed.

End Main.

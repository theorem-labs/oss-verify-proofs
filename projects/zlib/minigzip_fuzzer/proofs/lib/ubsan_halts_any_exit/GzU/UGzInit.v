
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzU.UGzInit — U4, on the UBSan image ([usegs]), from GzP.GzInit — gz_init's contract (gzwrite.c)

    malloc(2 * want) for [in]; for a compressing write malloc(want) for [out] and deflateInit2_; on a
    failure the blocks freed and gz_error(Z_MEM_ERROR, "out of memory").  The callees by their
    statements ([GzCallees], [GzDeflCalls], [GzContracts.gz_error_stmt]) at [gzio_callee_pc_u] / [gzio_pc_u], the
    caller's world by [GzEnvLaws.env_laws].  The UBSan code differs from the plain build's in:
    - its 32-byte frame: ra, s0 and s1 above 8 bytes it does not write ([C8 s0; C8 ra]);
    - the state's alignment check after the entry (from [UTrap.handle_align]);
    - the stream's address [file + 128] kept in s1 across deflateInit2_ (so the failure tail takes any s1);
    - want and direct reloaded before [size = want], and the success path returning direct (0) for its 0;
    - the return addresses.  The messages ("out of memory" at 0x10643, "1.3.1" at 0x102f1) are at the plain
      build's addresses. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzCallees
     GzDeflCalls GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGzLeaf.
Import ListNotations.
Open Scope Z_scope.

(** UBSan's check of the state's alignment: the trap on the branch's taken side. *)
Local Ltac br_trap := let K := fresh "K" in if_cases K; GiKit.br_norm K; [utrap_close K | clear K].

(** gz_init's malloc argument: (want << 1) as an unsigned int. *)
Lemma want2_val : forall w, 0 <= w < 2 ^ 31 ->
  Z.shiftr (Z.shiftl (bv_unsigned (Z_to_bv 64 w)) 33 mod 18446744073709551616) 32 = w * 2.
Proof.
  intros w Hw. rewrite unsigned_lit_wrap. rewrite (Z.mod_small w) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  replace (w * 2 ^ 33) with ((w * 2) * 2 ^ 32) by (rewrite <- Z.mul_assoc; reflexivity).
  apply Z.div_mul. lia.
Qed.

Lemma want2_val' : forall w, 0 <= w < 2 ^ 31 ->
  Z.shiftr (Z.shiftl w 33 mod 18446744073709551616) 32 = w * 2.
Proof.
  intros w Hw. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  replace (w * 2 ^ 33) with ((w * 2) * 2 ^ 32) by (rewrite <- Z.mul_assoc; reflexivity).
  apply Z.div_mul. lia.
Qed.

(** An unsigned int loaded by [lwu] from a 4-byte cell holding it. *)
Lemma zx32_wz : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** A stack pointer lowered by [k] (the stepper's form). *)
Lemma sp_minus : forall (sp : word) k, - bv_unsigned sp <= k <= 0 ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + k)) = bv_unsigned sp + k.
Proof.
  intros sp k Hk. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  rewrite unsigned_lit_wrap. rewrite Z.mod_small.
  - Lia.lia.
  - Lia.lia.
Qed.

(** Closes interval-list facts (disjointness, ranges) element by element. *)
Ltac fa_solve :=
  repeat match goal with
  | |- _ /\ _ => split
  | |- True => exact I
  | |- Forall _ [] => apply Forall_nil
  | |- Forall _ (_ :: _) => apply Forall_cons; [cbn [fst snd]; lia|]
  end.

(** Carries a cell run [H] across a store of [bs] at [a] outside it. *)
Ltac carry_frame H a bs :=
  let H' := fresh "H" in
  pose proof (rw_cells_frame usegs _ _ _ a bs H ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)) as H';
  clear H; rename H' into H.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

Section Init.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hmalloc : malloc_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_malloc : 32 + cstack_of CMalloc <= stack_of FGz_init.
Hypothesis Hgzerr : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.
Hypothesis Hstk_err : 32 + stack_of FGz_error <= stack_of FGz_init.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
Hypothesis Hfresh : gfresh_spec usegs gops addr.
Hypothesis Hfree : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis Hstk_free : 32 + cstack_of CFree <= stack_of FGz_init.
Hypothesis Hdinit : dinit2_spec usegs gops gzio_callee_pc_u cstack_of addr zrd d_tin d_tout dblocks env frame.
Hypothesis Halign : law_owned_align addr env.
Hypothesis Hstk_dinit : 32 + cstack_of CDeflateInit2_ <= stack_of FGz_init.
(** Writes outside a stream's private part and its allocations keep its state. *)
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzrd_weak : zrd_weak_law zrd.

(** "1.3.1" in rodata, as deflateInit2_ reads it. *)
Lemma version_bytes : forall m, mem_inv usegs m -> cstr usegs m (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x260)%Z) zlib_version14.
Proof using.
  intros m Hmi. split; [| unfold zlib_version14; fa_solve].
  apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

(** The model learns a fresh block's bytes from memory, with no step. *)
Lemma implM_gfresh_bind : forall {B : Type} p n (k : list Z -> M St B) s Q ms bs,
  bytes_at usegs (ms_mem ms) (addr p) (gz_bytes bs) -> zlen bs = n -> Forall (fun c => 0 <= c < 256) bs ->
  implM usegs (k bs) s Q ms -> implM usegs (mbind (gfresh gops p n) k) s Q ms.
Proof using Hfresh.
  intros B p n k s Q ms bs Hb Hn Hr Hk. eapply implM_bind.
  - apply (Hfresh p n s (fun bs' s' ms' => bs' = bs /\ s' = s /\ ms' = ms) ms bs Hb Hn Hr). auto.
  - intros a s' ms' (-> & -> & ->). exact Hk.
Qed.

(** [gb] is [g] but for the buffer fields (gz_init stores the pointers before setting [size]). *)
Definition same_but_bufs (gb g : G) : Prop :=
  g_self gb = g_self g /\ g_x gb = g_x g /\ g_mode gb = g_mode g /\ g_fd gb = g_fd g /\ g_path gb = g_path g
  /\ g_size gb = g_size g /\ g_want gb = g_want g /\ g_direct gb = g_direct g /\ g_how gb = g_how g
  /\ g_start gb = g_start g /\ g_eof gb = g_eof g /\ g_past gb = g_past g /\ g_level gb = g_level g
  /\ g_strategy gb = g_strategy g /\ g_reset gb = g_reset g /\ g_skip gb = g_skip g /\ g_seek gb = g_seek g
  /\ g_err gb = g_err g /\ g_msg gb = g_msg g /\ g_strm gb = g_strm g
  (* 1.4: the head's pad0 carries junk and again ([GzRel.pad0_14]) *)
  /\ g_junk gb = g_junk g /\ g_again gb = g_again g.

Lemma head_cells_sbb : forall gb g nxt inp outp start skip how eof past rst pad0 pad1, same_but_bufs gb g ->
  head_cells addr gb nxt inp outp start skip how eof past rst pad0 pad1
  = head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1.
Proof using.
  intros gb g nxt inp outp start skip how eof past rst pad0 pad1
         (Eself & Ex & Emode & Efd & Epath & Esize & Ewant & Edirect & Ehow & Estart & Eeof & Epast &
          Elevel & Estrat & Ereset & Eskip & Eseek & Eerr & Emsg & Estrm & Ejunk & Eagain).
  unfold head_cells, msg_addr, pad0_14. rewrite Ex, Emode, Efd, Epath, Esize, Ewant, Edirect, Elevel, Estrat, Eseek, Eerr, Emsg,
    Ejunk, Eagain.
  reflexivity.
Qed.

(** gz_init's failure arms end in gz_error on a handle with no buffers yet ([size] = 0, no stream
    state): the handle gz_error returns is related again, from what held at entry, what memory holds
    now of the z_stream and the path, and gz_error's post. *)
Lemma init_fail_rel : forall m' g gb g' err nxt inp outp start skip ni no ti to how eof past rst ao
                             pad0 pad1 p1 p2 inp' outp',
  let A := addr (g_self g) in
  rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  (exists j, rw_cells usegs m' (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j]) ->
  u8arr usegs m' (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  gz_ok g -> g_size g = 0 -> s_ain (g_strm g) = 0 -> s_z (g_strm g) = ZNone -> g_mode g = GZ_WRITE ->
  same_but_bufs gb g -> err_result gb err g' -> in_int err ->
  rw_cells usegs m' A (head_cells addr g' nxt inp' outp' start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr usegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((A, A + GZ_STATE_SIZE) :: fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)])) ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g' /\ gz_ok g'.
Proof using.
  intros m' g gb g' err nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 inp' outp' A
         Hzs Hz Hpath Hf Hdisj Hrng Hok Hs0 Hain Hz0 Hmode Hsb Her Herr Hhead' Hmsg'. subst A.
  destruct Her as (h' & e' & mg' & -> & He & Hh).
  destruct Hsb as (Eself & Ex & Emode & Efd & Epath & Esize & Ewant & Edirect & Ehow & Estart & Eeof & Epast &
                   Elevel & Estrat & Ereset & Eskip & Eseek & Eerr & Emsg & Estrm & Ejunk & Eagain).
  split.
  - exists nxt, inp', outp', start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
    split; [exact Hhead'|].
    cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how
         g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm g_again x_have x_next x_pos].
    rewrite ?Eself, ?Ex, ?Emode, ?Efd, ?Epath, ?Esize, ?Ewant, ?Edirect, ?Estrm.
    split; [exact Hzs|].
    split.
    { unfold gz_fields, out_live, comp_live. cbn [set_msg set_err set_have set_x g_size g_mode g_x g_start g_how g_eof g_past g_reset
        g_skip g_seek g_strm g_in g_out g_direct]. rewrite ?Esize, ?Emode, ?Estrm, ?Ex, ?Edirect. rewrite ?Hs0, ?Hmode, ?Hain.
      destruct Hf as (_ & _ & _ & _ & Hrst & Hskp & _ & _ & Hpin). rewrite Hmode in Hrst.
      split; [intros H; exfalso; apply H; reflexivity|].
      split; [intros [H _]; exfalso; apply H; reflexivity|].
      split; [intros [H _]; exfalso; apply H; reflexivity|].
      split; [intros H; exfalso; unfold GZ_WRITE, GZ_READ in H; discriminate|].
      split; [intros H; rewrite Ereset, Epast; exact (Hrst H)|].
      split; [rewrite Eskip; exact Hskp|].
      split; [intros H; exfalso; apply H; reflexivity|].
      split; [intros [H _]; exfalso; apply H; reflexivity|].
      (* P1 + P1d candidate (gzrel-nx-cand1): the next_in pin at size 0 is the entry's, kept (s_src, avail_in) *)
      intros _. split; [intros H; exfalso; apply H; reflexivity|].
      intros _. destruct (proj2 (Hpin Hmode) Hs0) as [Hp1 Hp2].
      split; first [exact Hp1 | exact Hp2 | reflexivity | assumption]. }
    split.
    { unfold gz_mem, out_live. cbn [set_msg set_err set_have set_x g_size g_mode g_direct g_strm g_path g_msg g_in g_out].
      rewrite ?Esize, ?Emode, ?Estrm, ?Edirect, ?Epath, ?Emsg. rewrite ?Hs0, ?Hain.
      split; [intros H; exfalso; apply H; reflexivity|].
      split; [intros [H _]; exfalso; apply H; reflexivity|].
      split; [intros H; exfalso; apply H; reflexivity|].
      split; [exact Hpath|].
      intros p bs Em. exact (proj1 (Hmsg' p bs Em)). }
    split.
    { unfold gz_zstate. cbn [set_msg set_err set_have set_x g_strm]. rewrite ?Estrm. rewrite Hz0. exact Hz. }
    unfold gz_fp, gz_allocs, gz_owned, z_allocs, fp_of in Hdisj, Hrng |- *.
    cbn [set_msg set_err set_have set_x g_self g_size g_strm g_path g_msg] in *.
    rewrite ?Eself, ?Esize, ?Estrm, ?Epath in *. rewrite Hs0, Hz0 in *.
    destruct (g_msg g) as [[q cs]|]; destruct mg' as [[p bs]|];
      [ pose proof (Hmsg' p bs eq_refl) as (_ & Hp1 & Hp2 & Hp3) | |
        pose proof (Hmsg' p bs eq_refl) as (_ & Hp1 & Hp2 & Hp3) | ];
      unfold fp_of in *; cbn [map app fst snd ivs_disjoint Z.eqb] in *;
      repeat match goal with
             | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
             | H : _ /\ _ |- _ => destruct H
             end;
      unfold GZ_STATE_SIZE in *; cbn [fst snd] in *;
      fa_solve.
  - pose proof Hok as (Hhave & Hnext & Hpos & Hmd & Hfd & Hsz & Hwnt & Hdir & Hhw & Hst & Heo & Hpa & Hlv & Hstr &
                       Hrs & Hsk & Hsk2 & Her2 & Hai & Hno & Hao & Hil & Hol & Hpt & Hpl & ?Hag).
    unfold gz_ok, out_live in *.
    cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how
         g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm g_again x_have x_next x_pos].
    rewrite ?Ex, ?Emode, ?Efd, ?Epath, ?Esize, ?Ewant, ?Edirect, ?Ehow, ?Estart, ?Eeof, ?Epast, ?Elevel,
            ?Estrat, ?Ereset, ?Eskip, ?Eseek, ?Estrm.
    unfold in_int in *.
    destruct He as [He|He]; destruct Hh as [Hh|Hh]; subst e' h'; unfold Z_MEM_ERROR in *; rewrite ?Ex;
      repeat split; try lia; try assumption;
      try (intros H; exfalso; apply H; exact Hs0); try (intros [H _]; exfalso; apply H; exact Hs0).

Qed.

(** What gz_init must leave alone of a handle with no buffers yet: the z_stream and the path. *)
Definition init_keep (g : G) : list (Z * Z) :=
  [(addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE);
   (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))].

(** With no buffers and no stream state, a handle owns its state block, its path, its message. *)
Lemma owned_size0 : forall g, g_size g = 0 -> s_z (g_strm g) = ZNone ->
  owned dblocks iblocks (Some g)
  = (g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g.
Proof using.
  intros g Hs Hz. unfold owned, gz_allocs, gz_owned, z_allocs. rewrite Hs, Hz. cbn [Z.eqb app].
  unfold msg_allocs. rewrite app_nil_r. reflexivity.
Qed.

(** [in] counts once [size] is set ([out] still unset). *)
Lemma gz_owned_in : forall g pi bs w, g_size g = 0 -> b_ptr (g_out g) = None -> w <> 0 ->
  gz_owned dblocks iblocks (set_size w (set_in {| b_ptr := Some pi; b_data := bs |} g))
  = (pi, zlen bs) :: gz_owned dblocks iblocks g.
Proof using.
  intros g pi bs w Hs Ho Hw. unfold gz_owned, buf_allocs, z_allocs.
  cbn [set_size set_in g_size g_in g_out g_path g_msg g_strm b_ptr b_data]. rewrite Hs, Ho.
  rewrite (proj2 (Z.eqb_neq w 0) Hw). reflexivity.
Qed.

(** What gz_init keeps of a handle with no buffers yet (the z_stream, the path), carried from [m] to
    [m']. *)
Lemma init_keep_carry : forall m m' g ni ti to no ao p1 p2,
  let A := addr (g_self g) in
  keeps usegs (init_keep g) m m' ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  (exists j, rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j]) ->
  u8arr usegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
  /\ (exists j, rw_cells usegs m' (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j])
  /\ u8arr usegs m' (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])).
Proof using.
  intros m m' g ni ti to no ao p1 p2 A Hk Hzs [j Hj] Hpath. subst A.
  split; [|split].
  - apply (rw_cells_agree usegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    cbn. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
  - exists j.
    apply (rw_cells_agree usegs m m' _ _ Hj). eapply keeps_agree_iv; [exact Hk| left; reflexivity| |].
    + unfold GZ_OFF_STRM, ZSTREAM_PUB. lia.
    + cbn. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. lia.
  - apply (u8arr_agree usegs m m' _ _ Hpath). eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| lia|].
    unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** The same, from what held at entry. *)
Lemma init_keep_facts : forall m m' g inp outp ni ti to no ao p1 p2,
  let A := addr (g_self g) in
  keeps usegs (init_keep g) m m' ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to -> s_z (g_strm g) = ZNone ->
  rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
  /\ (exists j, rw_cells usegs m' (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j])
  /\ u8arr usegs m' (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])).
Proof using.
  intros m m' g inp outp ni ti to no ao p1 p2 A Hk Hzs Hmem Hz Hz0. subst A.
  apply (init_keep_carry m m' g ni ti to no ao p1 p2 Hk Hzs).
  - unfold gz_zstate in Hz. rewrite Hz0 in Hz. exact Hz.
  - destruct Hmem as (_ & _ & _ & Hpath & _). exact Hpath.
Qed.

(** The regions kept since entry while the buffers are allocated: those, and the message. *)
Definition init_ks (g : G) : list (Z * Z) := init_keep g ++ fp_of addr (msg_allocs g).

Lemma msg_keep_fact : forall m m' g inp outp ni,
  keeps usegs (fp_of addr (msg_allocs g)) m m' -> gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  forall p bs, g_msg g = Some (p, bs) -> u8arr usegs m' (addr p) (gz_bytes (bs ++ [0])).
Proof using.
  intros m m' g inp outp ni Hk Hmem p bs Em. destruct Hmem as (_ & _ & _ & _ & Hmsg).
  apply (u8arr_agree usegs m m' _ _ (Hmsg p bs Em)).
  assert (Hin : In (addr p, addr p + (zlen bs + 1)) (fp_of addr (msg_allocs g)))
    by (unfold msg_allocs; rewrite Em; left; reflexivity).
  apply (keeps_agree_iv usegs _ m m' _ _ _ _ Hk Hin); [lia|].
  unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** The handle gz_init returns for a direct write: [in] allocated, [size] = [want], no [out], no
    stream state. *)
Lemma init_direct_rel : forall m' g pi bsm nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  gz_ok g -> g_size g = 0 -> s_ain (g_strm g) = 0 -> s_z (g_strm g) = ZNone -> g_mode g = GZ_WRITE ->
  b_ptr (g_out g) = None -> g_direct g <> 0 ->
  Z.of_nat (length bsm) = g_want g * 2 -> 0 < addr pi -> addr pi + g_want g * 2 < 2 ^ 63 ->
  Forall (fun iv => addr pi + g_want g * 2 <= fst iv \/ snd iv <= addr pi) (gz_fp addr dblocks iblocks g) ->
  rw_cells usegs m' (addr (g_self g))
    (head_cells addr (set_size (g_want g) g) nxt (addr pi) outp start skip how eof past rst pad0 pad1) ->
  rw_cells usegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  (exists j, rw_cells usegs m' (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j]) ->
  u8arr usegs m' (addr pi) bsm ->
  u8arr usegs m' (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  (forall p bs, g_msg g = Some (p, bs) -> u8arr usegs m' (addr p) (gz_bytes (bs ++ [0]))) ->
  (* P1 (gzrel-nx-cand1): 1.4's gz_init stored NULL to next_in *)
  ni = 0 ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g))
    (set_size (g_want g) (set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsm |} g))
  /\ gz_ok (set_size (g_want g) (set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsm |} g)).
Proof using.
  intros m' g pi bsm nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hf Hdisj Hrng Hok Hs0 Hain Hz0 Hmode Hout0 Hd Hlen Hp1 Hp2 Hsep Hhead Hzs Hz Hin Hpath Hmsg Hni0.
  assert (Hzl : zlen (map bv_unsigned bsm) = g_want g * 2) by (unfold zlen; rewrite length_map; lia).
  pose proof Hok as (Hhave & Hnext & Hpos & Hmd & Hfd & Hsz & Hwnt & Hdir & Hhw & Hst & Heo & Hpa & Hlv & Hstr &
                     Hrs & Hsk & Hsk2 & Her2 & Hai & Hno & Hao & Hil & Hol & Hpt & Hpl & ?Hag).
  split.
  - exists nxt, (addr pi), outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
    split; [exact Hhead|]. split; [exact Hzs|].
    split.
    { unfold gz_fields, out_live, comp_live.
      cbn [set_size set_in g_size g_in g_out g_mode g_direct g_x g_strm g_reset g_seek g_skip b_ptr].
      destruct Hf as (_ & _ & _ & _ & Hrst & Hskp & _ & _ & Hpin).
      split; [intros _; exists pi; split; reflexivity|].
      split; [intros [_ [H|H]]; [rewrite Hmode in H; unfold GZ_WRITE, GZ_READ in H; discriminate| exact (False_ind _ (Hd H))]|].
      split; [intros [_ [H|H]]; [rewrite Hmode in H; unfold GZ_WRITE, GZ_READ in H; discriminate| exact (False_ind _ (Hd H))]|].
      split; [intros H; rewrite Hmode in H; unfold GZ_WRITE, GZ_READ in H; discriminate|].
      split; [exact Hrst|].
      split; [exact Hskp|].
      split; [intros H; exfalso; apply H; exact Hain|].
      split; [intros (_ & _ & H); exfalso; exact (Hd H)|].
      (* P1 + P1d candidate (gzrel-nx-cand1): gz_init stored NULL to next_in (ni = 0); the entry's offset is 0
         (the pin's size-0 half), and avail_in is 0 *)
      intros _. split.
      - intros _. destruct (proj2 (Hpin Hmode) Hs0) as [Es Ea]. rewrite Es. right.
        split; [exact Hni0|]. split; [reflexivity| exact Ea].
      - intros Hw0. exfalso. lia. }
    split.
    { unfold gz_mem, out_live. cbn [set_size set_in g_size g_in g_out g_mode g_direct g_strm g_path g_msg b_data].
      split; [intros _; rewrite gz_bytes_unsigned; exact Hin|].
      split; [intros [_ [H|H]]; [rewrite Hmode in H; unfold GZ_WRITE, GZ_READ in H; discriminate| exact (False_ind _ (Hd H))]|].
      split; [intros H; exfalso; apply H; exact Hain|].
      split; [exact Hpath| exact Hmsg]. }
    split.
    { unfold gz_zstate. cbn [set_size set_in g_strm]. rewrite Hz0. exact Hz. }
    unfold gz_fp, gz_allocs. rewrite gz_owned_in by (assumption || lia). rewrite Hzl.
    cbn [set_size set_in g_self].
    unfold gz_fp, gz_allocs in Hdisj, Hrng, Hsep. unfold gz_owned, z_allocs in *. rewrite Hs0, Hz0 in *.
    clear Hhead Hzs Hz Hin Hpath Hmsg Hf Hok.
    destruct (g_msg g) as [[q cs]|];
      unfold fp_of in *; cbn [map app fst snd ivs_disjoint Z.eqb] in *;
      repeat match goal with
             | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
             | H : _ /\ _ |- _ => destruct H
             end;
      unfold GZ_STATE_SIZE in *; cbn [fst snd] in *;
      fa_solve.
  - unfold gz_ok, out_live in *.
    cbn [set_size set_in g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_start g_eof g_past
         g_level g_strategy g_reset g_skip g_seek g_err g_strm b_data g_again].
    rewrite Hs0 in Hnext, Hno, Hao. rewrite Hzl, Hmode. unfold in_int in *.
    repeat split; try lia; try assumption.
    all: try (intros _; cbn; lia).
    all: intros [_ [H|H]]; [unfold GZ_WRITE, GZ_READ in H; discriminate| exact (False_ind _ (Hd H))].
Qed.

(** The handle gz_init returns for a compressing write. *)
Definition init_ok_handle (g : G) (pi : ptr) (bi : list Z) (po : ptr) (bo : list Z) (d : DS) : G :=
  let g1 := set_size (g_want g) (set_z (ZDef d) (set_out (mkBuf (Some po) bo) (set_in (mkBuf (Some pi) bi) g))) in
  set_xnext 0 (set_nout 0 (set_aout (g_size g1) g1)).

Lemma gz_owned_ok : forall g pi bi po bo d, g_want g <> 0 ->
  gz_owned dblocks iblocks (init_ok_handle g pi bi po bo d)
  = (pi, zlen bi) :: (po, zlen bo) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g ++ dblocks d.
Proof using.
  intros g pi bi po bo d Hw. unfold init_ok_handle, gz_owned, buf_allocs, z_allocs, msg_allocs.
  cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_size g_in g_out g_path g_msg
       g_strm g_x b_ptr b_data s_z s_src s_ain s_nout s_aout].
  rewrite (proj2 (Z.eqb_neq _ 0) Hw). reflexivity.
Qed.

Lemma init_ok_rel : forall m' g pi bsm po bso d nxt inp outp start skip ni no how eof past rst ao
                           pad0 pad1 p1' p2',
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  gz_ok g -> g_size g = 0 -> s_ain (g_strm g) = 0 -> s_z (g_strm g) = ZNone -> g_mode g = GZ_WRITE ->
  g_direct g = 0 ->
  Z.of_nat (length bsm) = g_want g * 2 -> 0 < addr pi -> addr pi + g_want g * 2 < 2 ^ 63 ->
  Forall (fun iv => addr pi + g_want g * 2 <= fst iv \/ snd iv <= addr pi) (gz_fp addr dblocks iblocks g) ->
  Z.of_nat (length bso) = g_want g -> 0 < addr po -> addr po + g_want g < 2 ^ 63 ->
  Forall (fun iv => addr po + g_want g <= fst iv \/ snd iv <= addr po)
         (fp_of addr ((pi, g_want g * 2) :: owned dblocks iblocks (Some g))) ->
  ivs_disjoint (fp_of addr (dblocks d)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (dblocks d)) ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv)
                      (fp_of addr ((po, g_want g) :: (pi, g_want g * 2) :: owned dblocks iblocks (Some g))))
         (fp_of addr (dblocks d)) ->
  d_tin d = 0 -> d_tout d = 0 ->
  rw_cells usegs m' (addr (g_self g))
    (head_cells addr (set_size (g_want g) g) (addr po) (addr pi) (addr po) start skip how eof past rst pad0 pad1) ->
  rw_cells usegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head 0 (s_ain (g_strm g)) 0 (addr po) (g_want g) 0 p1' p2') ->
  zrd true m' (addr (g_self g) + GZ_OFF_STRM) d ->
  u8arr usegs m' (addr pi) bsm -> u8arr usegs m' (addr po) bso ->
  u8arr usegs m' (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  (forall p bs, g_msg g = Some (p, bs) -> u8arr usegs m' (addr p) (gz_bytes (bs ++ [0]))) ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g))
    (init_ok_handle g pi (map bv_unsigned bsm) po (map bv_unsigned bso) d)
  /\ gz_ok (init_ok_handle g pi (map bv_unsigned bsm) po (map bv_unsigned bso) d).
Proof using Hzrd_weak.
  intros m' g pi bsm po bso d nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2'
         Hf Hdisj Hrng Hok Hs0 Hain Hz0 Hmode Hd0 Hlen Hp1 Hp2 Hsep Hlo Ho1 Ho2 Hosep Hdd Hdr Hdf Htin Htout
         Hhead Hzs Hzrd Hin Hout Hpath Hmsg.
  assert (Hzl : zlen (map bv_unsigned bsm) = g_want g * 2) by (unfold zlen; rewrite length_map; lia).
  assert (Hzo : zlen (map bv_unsigned bso) = g_want g) by (unfold zlen; rewrite length_map; lia).
  pose proof Hok as (Hhave & Hnext & Hpos & Hmd & Hfd & Hsz & Hwnt & Hdir & Hhw & Hst & Heo & Hpa & Hlv & Hstr &
                     Hrs & Hsk & Hsk2 & Her2 & Hai & Hno & Hao & Hil & Hol & Hpt & Hpl & ?Hag).
  (* the footprint: the state block, [in], [out], the path, the message, the stream's blocks *)
  assert (Hfp : gz_fp addr dblocks iblocks (init_ok_handle g pi (map bv_unsigned bsm) po (map bv_unsigned bso) d)
                = ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: (addr pi, addr pi + g_want g * 2)
                   :: (addr po, addr po + g_want g)
                   :: fp_of addr ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g))
                  ++ fp_of addr (dblocks d)).
  { unfold gz_fp, gz_allocs. rewrite gz_owned_ok by lia. rewrite Hzl, Hzo. unfold fp_of. cbn [map].
    rewrite map_app. reflexivity. }
  assert (HL1 : ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: (addr pi, addr pi + g_want g * 2)
                   :: (addr po, addr po + g_want g)
                   :: fp_of addr ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g))
                /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63)
                     ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: (addr pi, addr pi + g_want g * 2)
                      :: (addr po, addr po + g_want g)
                      :: fp_of addr ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g))).
  { clear Hhead Hzs Hzrd Hin Hout Hpath Hmsg Hf Hok Hdd Hdr Hdf Hfp.
    rewrite (owned_size0 g Hs0 Hz0) in Hosep.
    unfold gz_fp, gz_allocs, gz_owned, z_allocs in Hdisj, Hrng, Hsep. rewrite Hs0, Hz0 in Hdisj, Hrng, Hsep.
    unfold msg_allocs in *.
    destruct (g_msg g) as [[q cs]|];
      unfold fp_of in *; cbn [map app fst snd ivs_disjoint Z.eqb] in *;
      repeat match goal with
             | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
             | H : _ /\ _ |- _ => destruct H
             end;
      unfold GZ_STATE_SIZE in *; cbn [fst snd] in *;
      fa_solve. }
  destruct HL1 as [HL1d HL1r].
  assert (Hdisj' : ivs_disjoint (gz_fp addr dblocks iblocks
                                   (init_ok_handle g pi (map bv_unsigned bsm) po (map bv_unsigned bso) d))).
  { rewrite Hfp. apply ivs_disjoint_app; [exact HL1d| exact Hdd|].
    refine (Forall_impl _ _ Hdf). intros jv Hjv. apply Forall_forall. intros iv Hiv. rewrite Forall_forall in Hjv.
    assert (Hiv' : In iv (fp_of addr ((po, g_want g) :: (pi, g_want g * 2) :: owned dblocks iblocks (Some g)))).
    { rewrite (owned_size0 g Hs0 Hz0). cbn [fp_of map fst snd] in Hiv |- *.
      destruct Hiv as [E|[E|[E|E]]].
      - right; right; left. exact E.
      - right; left. exact E.
      - left. exact E.
      - right; right; right. exact E. }
    specialize (Hjv iv Hiv'). lia. }
  assert (Hrng' : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63)
                    (gz_fp addr dblocks iblocks (init_ok_handle g pi (map bv_unsigned bsm) po (map bv_unsigned bso) d))).
  { rewrite Hfp. apply Forall_app. split; [exact HL1r| exact Hdr]. }
  split.
  - exists (addr po), (addr pi), (addr po), start, skip, 0, (addr po), 0, 0, how, eof, past, rst, (g_want g),
           pad0, pad1, p1', p2'.
    split; [exact Hhead|]. split; [exact Hzs|].
    split.
    { unfold gz_fields, out_live, comp_live, init_ok_handle.
      cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_size g_in g_out g_mode g_direct
           g_x g_strm g_reset g_seek g_skip b_ptr x_have x_next x_pos s_ain s_src s_nout s_aout s_z].
      destruct Hf as (_ & _ & _ & _ & Hrst & Hskp & _ & _ & Hpin).
      split; [intros _; exists pi; split; reflexivity|].
      split; [intros _; exists po; split; reflexivity|].
      split; [intros _ _; lia|].
      split; [intros H; rewrite Hmode in H; unfold GZ_WRITE, GZ_READ in H; discriminate|].
      split; [exact Hrst|].
      split; [exact Hskp|].
      split; [intros H; exfalso; apply H; exact Hain|].
      split; [intros _; split; lia|].
      (* P1 + P1d candidate (gzrel-nx-cand1): gz_init stored NULL to next_in (ni = 0); the entry's offset is 0
         (the pin's size-0 half), and avail_in is 0 *)
      intros _. split.
      - intros _. destruct (proj2 (Hpin Hmode) Hs0) as [Es Ea]. rewrite Es. right.
        split; [reflexivity|]. split; [reflexivity| exact Ea].
      - intros Hw0. exfalso. lia. }
    split.
    { unfold gz_mem, out_live, init_ok_handle.
      cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_size g_in g_out g_mode g_direct
           g_strm g_path g_msg b_data s_ain s_src].
      split; [intros _; rewrite gz_bytes_unsigned; exact Hin|].
      split; [intros _; rewrite gz_bytes_unsigned; exact Hout|].
      split; [intros H; exfalso; apply H; exact Hain|].
      split; [exact Hpath| exact Hmsg]. }
    split.
    { unfold gz_zstate, init_ok_handle.
      cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_strm s_z g_reset].
      split; [match goal with |- zrd ?b _ _ _ => destruct b; [exact Hzrd| exact (Hzrd_weak _ _ _ Hzrd)] end|].
      split; [rewrite Htin; reflexivity| rewrite Htout; reflexivity]. }
    split; [exact Hdisj'| exact Hrng'].
  - unfold init_ok_handle, gz_ok, out_live in *.
    cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_x g_mode g_fd g_path g_size g_want
         g_in g_out g_direct g_how g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm b_data
         x_have x_next x_pos s_ain s_nout s_aout s_src s_z g_again].
    rewrite Hzl, Hzo. unfold in_int in *.
    repeat split; try lia; try assumption.
    all: intros _; rewrite Hmode; cbn; lia.
Qed.

Theorem gz_init_ok :
  gz_init_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof using Hzrd_weak Hzrd_frame Hstk_dinit Halign Hdinit Hstk_free Hfree Hfresh Hstk_err Hgzerr Hstk_malloc Hcstk Hmalloc Hlaws client cstack_of gbind_mbind gret_mret.
  unfold gz_init_stmt, gz_contract, call_contract. intros g file Hs0 Hmode Hain Hz0 Hout0 Hmsgok.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [Hf Ha0] Hlo Hsp Hfc.
  subst a0. unfold gzio_pc_u.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep. cbn [owned gz_allocs fp_of map] in Hssep.
  apply Forall_inv in Hssep. cbn [fst snd] in Hssep.
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  rewrite <- Hfile in Hssep. unfold GZ_STATE_SIZE in Hssep.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead.
  (* the path's block: outside the stack and the state block *)
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss_all. rewrite (owned_size0 g Hs0 Hz0) in Hss_all.
  unfold fp_of in Hss_all. cbn [map fst snd] in Hss_all. apply Forall_cons_iff in Hss_all.
  destruct Hss_all as [_ Hss_all]. apply Forall_cons_iff in Hss_all. destruct Hss_all as [Hpssep _].
  pose proof Hdisj as Hpdisj. unfold gz_fp in Hpdisj.
  change (gz_allocs dblocks iblocks g) with (owned dblocks iblocks (Some g)) in Hpdisj.
  rewrite (owned_size0 g Hs0 Hz0) in Hpdisj.
  unfold fp_of in Hpdisj. cbn [map fst snd ivs_disjoint] in Hpdisj. destruct Hpdisj as [Hpdisj _].
  apply Forall_cons_iff in Hpdisj. destruct Hpdisj as [Hpdisj _]. cbn [fst snd] in Hpdisj.
  rewrite <- Hfile in Hpdisj. unfold GZ_STATE_SIZE in Hpdisj.
  assert (Hin_path : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                        (fp_of addr (owned dblocks iblocks (Some g))))
    by (rewrite (owned_size0 g Hs0 Hz0); cbn [fp_of map fst snd]; right; left; reflexivity).
  assert (Hin_blk : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some g))))
    by (rewrite Hfile; cbn [owned gz_allocs fp_of map fst snd]; left; reflexivity).
  assert (Hkeep_O : forall x, ~ outside (init_keep g) x -> ~ outside (fp_of addr (owned dblocks iblocks (Some g))) x).
  { apply not_outside_sub. unfold init_keep. rewrite <- Hfile.
    apply Forall_cons; [exists (file, file + 248); split; [exact Hin_blk| cbn; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia]|].
    apply Forall_cons; [eexists; split; [exact Hin_path| cbn; lia]| apply Forall_nil]. }
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  assert (Hkeep_stk : forall x, ~ outside (init_keep g) x -> outside [(lo, bv_unsigned sp)] x).
  { apply outside_one_of. unfold init_keep. rewrite <- Hfile. unfold GZ_OFF_STRM, GZ_STATE_SIZE.
    cbn [fst snd] in Hpssep. fa_solve. }
  pose proof (keep_intro _ Hzs) as Kzs. clear Hzs.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as HAal. rewrite <- Hfile in HAal.
  pose proof (Hcstk CMalloc). carve_frame 16%nat Hst.
  unfold gz_init. rewrite gbind_mbind.
  unfold implM. apply impl_from_evt.
  zstep. zstep. zstep. zstep. zstep. zstep. br_trap.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => first [rename mm into m1 | idtac] end.
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep.
  ileave. eapply implM_bind.
  { pose proof Hst as (Hlo0 & _ & _).
    eapply (Hmalloc (owned dblocks iblocks (Some g)) (g_want g * 2)).
    - lia.
    - eapply (Lpush c s m m1 _ sp _ tp lo Henv).
      + rewrite sp_minus by lia. lia.
      + eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [Hx1 _]. split; [exact Hx1| exact I].
      + exact WM.
      + exact Hmi.
    - f_equal. apply want2_val'. lia.
    - rewrite sp_minus by lia. lia.
    - rewrite sp_minus by lia. replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  pose proof Hst as (Hlo0 & _ & _).
  intros pin st1 ms1 Hpost.
  destruct Hpost as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' &
                     F1 & fc1 & m2 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
  subst ms1.
  replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0x28)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0x28)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hag : agree_on m1 m2 file 136).
  { eapply keeps_agree; [exact Hkp1|]. eapply inside_K; [exact Hin_blk| lia| lia]. }
  assert (Hhead2 := rw_cells_agree usegs m1 m2 file _ Hhead Hag).
  assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
  { apply (rw_cells_agree usegs m1 m2 _ _ FR). intros x Hx. cbn in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
  clear Hhead FR. rename Hhead2 into Hhead. rename FR2 into FR.
  pose proof (munch_keeps usegs _ _ m m1 MU WM Hkeep_stk) as Hk1.
  pose proof (keeps_sub usegs _ _ m1 m2 Hkp1 Hkeep_O) as Hk2.
  pose proof (keeps_trans usegs _ _ _ _ Hk1 Hk2) as Hk12. clear Hk1 Hk2.
  destruct (Lown c s m m1 _ sp tp lo Henv) as [_ Hf1].
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [Hx1 _]. split; [exact Hx1| exact I]. }
  { exact WM. }
  { exact Hmi. }
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi2.
  assert (Hkeep_head : forall x, ~ outside (init_keep g) x -> outside [(file, file + 136)] x).
  { apply outside_one_of. unfold init_keep. rewrite <- Hfile. unfold GZ_OFF_STRM, GZ_STATE_SIZE. fa_solve. }
  pose proof (munch_refl [(file, file + 136)] m2) as MU2. pose proof (wmono_refl usegs m2) as WM2.
  destruct pin as [pi|].
  2: { (* malloc NULL: gz_error(Z_MEM_ERROR, "out of memory"), -1 *)
    cbn in HR1. subst a0'. rewrite gbind_mbind.
    unfold implM. apply impl_from_evt.
    zstep.
    assert (Eb : Z_to_le_bytes 8 0 = cbytes (C8 (Z_to_bv 64 0))) by (vm_compute; reflexivity).
    rewrite Eb.
    destruct (store_cell usegs m2 file _ 48 _ (C8 (Z_to_bv 64 0)) [(file, file + 136)] Hhead eq_refl eq_refl I Hmi2)
      as (Hhead3 & MU3 & WM3 & Hmi3); [cbn; left; lia|].
    assert (FR3 := rw_cells_frame usegs m2 _ _ (file + Z.of_nat 48) (cbytes (C8 (Z_to_bv 64 0))) FR ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)).
    remember (write_to_mem m2 (wa (file + Z.of_nat 48)) (cbytes (C8 (Z_to_bv 64 0)))) as m3 eqn:Em3.
    cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in Hhead3.
    clear Hhead FR. rename Hhead3 into Hhead. rename FR3 into FR.
    pose proof (keeps_trans usegs _ _ _ _ Hk12 (munch_keeps usegs _ _ m2 m3 MU3 WM3 Hkeep_head)) as Hk3.
    zstep. first [if_lit | idtac].
    zstep. zstep. zstep. zstep. zstep.
    ileave. eapply implM_bind.
    { eapply (Hgzerr g Z_MEM_ERROR (Some msg_out_of_memory) (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x4cf)%Z)
                [(fst (g_path g), zlen (snd (g_path g)) + 1)] nxt 0 outp start skip how eof past rst pad0 pad1).
      - unfold in_int, Z_MEM_ERROR. lia.
      - unfold in_int. lia.
      - rewrite <- Hfile. lia.
      - rewrite <- Hfile. unfold GZ_STATE_SIZE. lia.
      - exact Hplen.
      - left. reflexivity.
      - cbn [fp_of map]. apply Forall_cons; [cbn [fst snd]; rewrite <- Hfile; unfold GZ_STATE_SIZE; lia| apply Forall_nil].
      - exact Hmsgok.
      - intros p bs Em. eapply msg_addr_pos; [exact Hrng| exact Em].
      - destruct (Lown c st1 m2 m3 _ (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo Henv1) as [Henv3 _].
        + eapply munch_weaken; [| exact MU3]. intros x [_ Hx]. split; [| exact I].
          pose proof (outside_mem _ _ _ x Hin_blk Hx). lia.
        + exact WM3.
        + exact Hmi3.
        + eapply Lperm; [| exact Henv3]. rewrite (owned_size0 g Hs0 Hz0). apply perm_skip.
          apply Permutation_cons_append.
      - split; [rewrite <- Hfile; exact Hhead|].
        split.
        { destruct Hmem as (_ & _ & _ & Hpm & _). split; [| exact Hpath].
          apply (bytes_at_agree usegs m m3 _ _ (proj1 Hpm)). eapply keeps_agree_iv; [exact Hk3| right; left; reflexivity| lia|].
          unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
        split; [rewrite Hfile; reflexivity|].
        split; [rewrite gzw_wz; reflexivity|].
        split; [split; [apply oom_bytes_u; exact Hmi3| unfold msg_out_of_memory; fa_solve]|].
        split; [apply ro_bytes_b_sound; vm_compute; reflexivity|].
        split; [unfold zlen, msg_out_of_memory; cbn; lia| split; [reflexivity| intros E; exfalso; exact (E eq_refl)]].
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc1. }
    intros g' st2 ms2 Hpost2.
    destruct Hpost2 as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                        F2 & fc2 & m4 & Ems2 & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR2).
    subst ms2. destruct HR2 as (Her' & Hmok4 & Hhead4 & Hmsg4).
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0x74)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0x74)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    assert (FR4 : rw_cells usegs m4 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs m3 m4 _ _ FR). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr2); [rewrite sp_minus by lia; lia| exact I]. }
    assert (Hk4 : keeps usegs (init_keep g) m3 m4) by (unfold init_keep; exact Hkp2).
    clear FR. rename FR4 into FR.
    rewrite gret_mret. apply implM_ret.
    zstep. zstep. zstep. zstep. zstep.
    assert (Hg' : g_size g' = 0 /\ s_z (g_strm g') = ZNone /\ g_path g' = g_path g /\ g_self g' = g_self g).
    { destruct Her' as (h' & e' & mg' & -> & _ & _). cbn. repeat split; assumption || reflexivity. }
    destruct Hg' as (Hs0' & Hz0' & Epath' & Eself').
    destruct (Lown c st1 m2 m3 _ (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo Henv1) as [_ Hf3].
    { eapply munch_weaken; [| exact MU3]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_blk Hx). lia. }
    { exact WM3. }
    { exact Hmi3. }
    assert (Hspm : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) <= bv_unsigned sp) by (rewrite sp_minus by lia; lia).
    pose proof (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)) as Hf2.
    pose proof (Lmono _ _ _ _ _ _ _ [] [] Hf3 Hspm (fun x H => H)) as Hf3'.
    pose proof (Lmono _ _ _ _ _ _ _ [] [] Hfr2 Hspm (fun x H => H)) as Hf4.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc2|].
    split.
    { cbn [fst]. eapply (Lpop c st2 m4 _ sp (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo s m _).
      - eapply Lperm; [| exact Henv2]. rewrite (owned_size0 g' Hs0' Hz0'). rewrite Epath'. apply perm_skip.
        apply Permutation_sym. apply Permutation_cons_append.
      - exact Henv.
      - exact Hspm.
      - rewrite sp_minus by lia. pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hs4. cbn in Hs4.
        change (Z.of_nat 16) with 16 in Hs4.
        replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hs4 by lia. exact Hs4. }
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf1 (Ltrans _ _ _ _ _ _ _ _ _ Hf2 (Ltrans _ _ _ _ _ _ _ _ _ Hf3' Hf4)))|].
    split; [apply keeps_nil|].
    unfold res_w, res_int. cbn [fst snd].
    split; [| split; [right; reflexivity| destruct Her' as (h' & e' & mg' & -> & _ & _); cbn; repeat split; first [reflexivity | (unfold size_want; right; reflexivity) | (unfold size_want; left; cbn in Hs0' |- *; exact Hs0')]]].
    split.
    2: { split; [| split; [exact Hmok4| unfold out_ok, comp_live; intros [Hsg _]; exfalso; apply Hsg;
                destruct Her' as (h' & e' & mg' & -> & _ & _); cbn; exact Hs0]]. unfold fresh_ok. destruct Her' as (h' & e' & mg' & -> & _ & _).
         cbn [set_msg set_err set_have set_x g_size g_strm g_direct g_out].
         split; [intros _; split; [exact Hain| exact Hz0]| intros Hdd; split; [exact (Hout0 Hdd)| exact Hz0]]. }
    split; [rewrite gzw_wz; reflexivity|].
    unfold keep in Kzs. rewrite Hfile in Kzs, Hz.
    assert (Hsb : same_but_bufs g g) by (repeat split).
    destruct (init_keep_facts m m4 g inp outp ni ti to no ao p1 p2 (keeps_trans usegs _ _ _ _ Hk3 Hk4) Kzs Hmem Hz Hz0)
      as (Hzs4 & Hz4 & Hpath4).
    destruct (init_fail_rel m4 g g g' Z_MEM_ERROR nxt inp outp start skip ni no ti to how eof past rst ao
                pad0 pad1 p1 p2 0 outp Hzs4 Hz4 Hpath4 Hfields Hdisj Hrng Hgok Hs0 Hain Hz0 Hmode Hsb Her'
                ltac:(unfold in_int, Z_MEM_ERROR; lia) Hhead4 Hmsg4)
      as [Hrel4 Hok4].
    split.
    + split; [rewrite Eself'; exact Hfile| rewrite Hfile; exact Hrel4].
    + intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok4| split; [lia| unfold GZ_STATE_SIZE; lia]]. }
  (* malloc gave [in] *)
  cbn in HR1. destruct HR1 as (Ea0 & Hpi_pos & Hpi_hi & Hpi_wr & (bsm & Hbsm_len & Hbsm) & Hpi_sep). subst a0'.
  rewrite gbind_mbind.
  apply (implM_gfresh_bind pi (g_want g * 2) _ st1 _ _ (map bv_unsigned bsm)).
  { cbn [ms_mem MS]. rewrite gz_bytes_unsigned. exact Hbsm. }
  { unfold zlen. rewrite length_map. lia. }
  { apply unsigned_bytes_range. }
  set (gi := set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsm |} g).
  assert (Egi : same_but_bufs gi g) by (repeat split).
  change (g_direct gi) with (g_direct g). change (g_want gi) with (g_want g).
  pose proof (keep_intro _ Hbsm) as Kbsm. clear Hbsm.
  (* what every arm uses: the regions kept since entry (the z_stream, the path, the message), where the
     blocks lie *)
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hsm. rewrite (owned_size0 g Hs0 Hz0) in Hsm.
  cbn [fp_of map] in Hsm. apply Forall_inv_tail, Forall_inv_tail in Hsm.
  pose proof Hdisj as Hdm. unfold gz_fp in Hdm.
  change (gz_allocs dblocks iblocks g) with (owned dblocks iblocks (Some g)) in Hdm.
  rewrite (owned_size0 g Hs0 Hz0) in Hdm. cbn [fp_of map ivs_disjoint fst snd] in Hdm.
  destruct Hdm as [Hdm _]. apply Forall_inv_tail in Hdm.
  assert (Hdm' : disj_all [(file, file + 248)] (fp_of addr (msg_allocs g))).
  { unfold disj_all. refine (Forall_impl _ _ Hdm). intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *.
    rewrite <- Hfile in Hab. unfold GZ_STATE_SIZE in Hab. split; [lia| exact I]. }
  assert (Hkm2 : keeps usegs (fp_of addr (msg_allocs g)) m m2).
  { eapply keeps_trans; [eapply disj_all_keeps; [exact MU| exact WM|]|].
    { unfold disj_all. refine (Forall_impl _ _ Hsm). intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *.
      split; [lia| exact I]. }
    eapply keeps_sub; [exact Hkp1|]. apply not_outside_sub. rewrite (owned_size0 g Hs0 Hz0).
    apply Forall_forall. intros iv Hiv. exists iv. split; [right; right; exact Hiv| lia]. }
  assert (HkS2 : keeps usegs (init_ks g) m m2) by exact (keeps_app usegs _ _ _ _ Hk12 Hkm2).
  assert (HKS_O : forall x, ~ outside (init_ks g) x -> ~ outside (fp_of addr (owned dblocks iblocks (Some g))) x).
  { intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). apply in_app_or in Hin.
    destruct Hin as [Hin|Hin].
    - apply Hkeep_O. apply (inside_K _ x 1 lo' hi'); [exact Hin| lia| lia| lia].
    - rewrite (owned_size0 g Hs0 Hz0). apply (inside_K _ x 1 lo' hi'); [right; right; exact Hin| lia| lia| lia]. }
  assert (HKS_head : disj_all [(file, file + 136)] (init_ks g)).
  { unfold init_ks, init_keep, disj_all. apply Forall_app. split.
    - rewrite <- Hfile. unfold GZ_OFF_STRM, GZ_STATE_SIZE. cbn [fst snd] in Hpdisj.
      apply Forall_cons; [cbn [fst snd disjoint_from]; split; [lia| exact I]|].
      apply Forall_cons; [cbn [fst snd disjoint_from]; split; [lia| exact I]| apply Forall_nil].
    - refine (disj_all_shrink _ _ file (file + 136) _ Hdm' _ _); lia. }
  assert (Hin_blk1 : In (file, file + 248) (fp_of addr ((pi, g_want g * 2) :: owned dblocks iblocks (Some g))))
    by (right; exact Hin_blk).
  assert (Hspm : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) <= bv_unsigned sp) by (rewrite sp_minus by lia; lia).
  pose proof (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)) as Hf2.
  pose proof (Forall_inv Hpi_sep) as Hps. cbn [fst snd] in Hps. rewrite <- Hfile in Hps. unfold GZ_STATE_SIZE in Hps.
  (* the failure tail at 0x1802c: gz_error(state, Z_MEM_ERROR, "out of memory"), return -1 *)
  assert (TAIL : forall (gb : G) (stA : St) (mA : mem)
                        (raA t0A t1A t2A a0A a1A a2A a3A a4A a5A a6A a7A t3A t4A t5A t6A : word)
                        (FA : bvmap 5 word) (fcA : bv 32) (inpA outpA : Z),
    same_but_bufs gb g -> (g_direct gb <> 0 -> b_ptr (g_out gb) = None) -> a2A = Z_to_bv 64 (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x4cf)%Z) -> frm0 fcA -> mem_inv usegs mA ->
    env c stA mA (owned dblocks iblocks (Some g)) (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo ->
    frame c s stA m mA sp [] ->
    rw_cells usegs mA (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
    rw_cells usegs mA (addr (g_self g)) (head_cells addr g nxt inpA outpA start skip how eof past rst pad0 pad1) ->
    rw_cells usegs mA (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
    (exists j, rw_cells usegs mA (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j]) ->
    u8arr usegs mA (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
    implM usegs (gbind gops (gz_error gops gb Z_MEM_ERROR (Some msg_out_of_memory)) (fun g' => gret gops (g', -1)))
      stA
      (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
         (fun r : G * Z => owned dblocks iblocks (Some (fst r)))
         (fun r sx mx ax => res_w usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file r sx mx ax
                            /\ ((snd r = 0 /\ g_size (fst r) <> 0) \/ snd r = -1)
                            /\ g_fd (fst r) = g_fd g /\ g_mode (fst r) = g_mode g
                            /\ s_ain (g_strm (fst r)) = s_ain (g_strm g)
                            /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_seek (fst r) = g_seek g
                            /\ g_skip (fst r) = g_skip g /\ s_src (g_strm (fst r)) = s_src (g_strm g)
                            /\ g_direct (fst r) = g_direct g
                            (* P1e candidate: gz_init_stmt's appended conjunct *)
                            /\ size_want (fst r)))
      (MS (mkR raA (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0A t1A t2A (Z_to_bv 64 file) s1 a0A a1A a2A a3A a4A
               a5A a6A a7A s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3A t4A t5A t6A)
          FA (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0x68)%Z)) fcA None mA (seg_rom usegs))).
  { intros gb stA mA raA t0A t1A t2A a0A a1A a2A a3A a4A a5A a6A a7A t3A t4A t5A t6A FA fcA inpA outpA
           Hsb HoutA Ea2 HfcA HmiA HenvA HfA FRA HheadA HzsA HzA HpathA.
    subst a2A.
    pose proof Hsb as (Eself & Ex & Emode' & Efd & Epath & Esize & Ewant & Edirect & Ehow & Estart & Eeof & Epast &
                       Elevel & Estrat & Ereset & Eskip & Eseek & Eerr & Emsg & Estrm & Ejunk & Eagain).
    rewrite gbind_mbind. unfold implM. apply impl_from_evt.
    zstep. zstep. zstep.
    ileave. eapply implM_bind.
    { eapply (Hgzerr gb Z_MEM_ERROR (Some msg_out_of_memory) (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x4cf)%Z)
                [(fst (g_path g), zlen (snd (g_path g)) + 1)] nxt inpA outpA start skip how eof past rst pad0 pad1).
      - unfold in_int, Z_MEM_ERROR. lia.
      - unfold in_int. rewrite Eerr. lia.
      - rewrite Eself, <- Hfile. lia.
      - rewrite Eself, <- Hfile. unfold GZ_STATE_SIZE. lia.
      - rewrite Epath. exact Hplen.
      - rewrite Epath. left. reflexivity.
      - rewrite Eself. cbn [fp_of map]. apply Forall_cons; [cbn [fst snd]; rewrite <- Hfile; unfold GZ_STATE_SIZE; lia| apply Forall_nil].
      - unfold msg_ok. rewrite Eerr, Emsg. exact Hmsgok.
      - intros p bs Em. rewrite Emsg in Em. eapply msg_addr_pos; [exact Hrng| exact Em].
      - eapply Lperm; [| exact HenvA]. rewrite (owned_size0 g Hs0 Hz0). unfold msg_allocs. rewrite Eself, Emsg.
        apply perm_skip. apply Permutation_cons_append.
      - split; [rewrite (head_cells_sbb gb g nxt inpA outpA start skip how eof past rst pad0 pad1 Hsb), Eself;
                exact HheadA|].
        split; [rewrite Epath; split; [exact (proj1 HpathA)| exact Hpath]|].
        split; [rewrite Eself, <- Hfile; reflexivity|].
        split; [rewrite gzw_wz; reflexivity|].
        split; [split; [apply oom_bytes_u; exact HmiA| unfold msg_out_of_memory; fa_solve]|].
        split; [apply ro_bytes_b_sound; vm_compute; reflexivity|].
        split; [unfold zlen, msg_out_of_memory; cbn; lia| split; [reflexivity| intros E; exfalso; exact (E eq_refl)]].
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact HfcA. }
    intros g' st8 ms8 Hpost8.
    destruct Hpost8 as (w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 &
                        F8 & fc8 & m8 & Ems8 & Hfc8 & Henv8 & Hfr8 & Hkp8 & HR8).
    subst ms8. destruct HR8 as (Her' & Hmok8 & Hhead8 & Hmsg8).
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0x74)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0x74)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    assert (FR8 : rw_cells usegs m8 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs mA m8 _ _ FRA). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr8); [rewrite sp_minus by lia; lia| exact I]. }
    rewrite gret_mret. apply implM_ret.
    zstep. zstep. zstep. zstep. zstep.
    assert (Hg' : g_size g' = 0 /\ s_z (g_strm g') = ZNone /\ g_path g' = g_path g /\ g_self g' = g_self g).
    { destruct Her' as (h' & e' & mg' & -> & _ & _). cbn. rewrite Esize, Estrm, Epath, Eself.
      repeat split; assumption || reflexivity. }
    destruct Hg' as (Hs0' & Hz0' & Epath' & Eself').
    assert (Hk8 : keeps usegs (init_keep g) mA m8) by (unfold init_keep; rewrite <- Eself; exact Hkp8).
    destruct (init_keep_carry mA m8 g ni ti to no ao p1 p2 Hk8 HzsA HzA HpathA) as (Hzs8 & Hz8 & Hpath8).
    rewrite Eself in Hhead8, Hmsg8.
    destruct (init_fail_rel m8 g gb g' Z_MEM_ERROR nxt inp outp start skip ni no ti to how eof past rst ao
                pad0 pad1 p1 p2 inpA outpA Hzs8 Hz8 Hpath8 Hfields Hdisj Hrng Hgok Hs0 Hain Hz0 Hmode Hsb Her'
                ltac:(unfold in_int, Z_MEM_ERROR; lia) Hhead8 Hmsg8) as [Hrel8 Hok8].
    pose proof (Lmono _ _ _ _ _ _ _ [] [] Hfr8 Hspm (fun x H => H)) as Hf8.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc8|].
    split.
    { cbn [fst]. eapply (Lpop c st8 m8 _ sp (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo s m _).
      - eapply Lperm; [| exact Henv8]. rewrite (owned_size0 g' Hs0' Hz0'). rewrite Epath'. apply perm_skip.
        apply Permutation_sym. apply Permutation_cons_append.
      - exact Henv.
      - exact Hspm.
      - rewrite sp_minus by lia. pose proof (stk_of_rw_cells usegs _ _ _ FR8) as Hs8. cbn in Hs8.
        change (Z.of_nat 16) with 16 in Hs8.
        replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hs8 by lia. exact Hs8. }
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ HfA Hf8)|].
    split; [apply keeps_nil|].
    unfold res_w, res_int. cbn [fst snd].
    split; [| split; [right; reflexivity| destruct Her' as (h' & e' & mg' & -> & _ & _); cbn; rewrite Efd, Emode', Estrm; rewrite ?Ex, ?Eseek, ?Eskip, ?Edirect; repeat split; first [reflexivity | (unfold size_want; right; reflexivity) | (unfold size_want; left; cbn in Hs0' |- *; exact Hs0')]]].
    split.
    2: { split; [| split; [exact Hmok8| unfold out_ok, comp_live; intros [Hsg _]; exfalso; apply Hsg;
                destruct Her' as (h' & e' & mg' & -> & _ & _); cbn; rewrite Esize; exact Hs0]]. unfold fresh_ok. destruct Her' as (h' & e' & mg' & -> & _ & _).
         cbn [set_msg set_err set_have set_x g_size g_strm g_direct g_out].
         rewrite Estrm. split; [intros _; split; [exact Hain| exact Hz0]| intros Hdd; split; [exact (HoutA Hdd)| exact Hz0]]. }
    split; [rewrite gzw_wz; reflexivity|].
    split.
    + split; [rewrite Eself'; exact Hfile| rewrite Hfile; exact Hrel8].
    + intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok8| split; [lia| unfold GZ_STATE_SIZE; lia]]. }
  unfold implM. apply impl_from_evt.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m3 end.
  zstep. br K.
  (* 1.4: direct is tested first; want is loaded on each branch (lwu for malloc, lw for size) *)
  zstep. rewrite sx32_wz by lia. zstep. brf K2.
  - (* compressing write: malloc(want) for [out] *)
    assert (Hd0 : g_direct g = 0) by (apply (mod64_int_eq_l _ 0 K2); lia).
    ileave. rewrite (proj2 (Z.eqb_eq _ _) Hd0). rewrite gbind_mbind.
    unfold implM. apply impl_from_evt.
    zstep. rewrite zx32_wz by lia. zstep.
    destruct (Lown c st1 m2 m3 _ (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo Henv1) as [Henv3 Hf3].
    { eapply munch_weaken; [| exact MU2]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_blk1 Hx). lia. }
    { exact WM2. }
    { exact Hmi2. }
    assert (HkS3 : keeps usegs (init_ks g) m m3).
    { eapply keeps_trans; [exact HkS2|]. eapply disj_all_keeps; [exact MU2| exact WM2| exact HKS_head]. }
    assert (Hkpi3 : keeps usegs [(addr pi, addr pi + g_want g * 2)] m2 m3).
    { eapply disj_all_keeps; [exact MU2| exact WM2|]. apply Forall_cons; [| apply Forall_nil].
      cbn [fst snd disjoint_from]. split; [lia| exact I]. }
    ileave. eapply implM_bind.
    { eapply (Hmalloc ((pi, g_want g * 2) :: owned dblocks iblocks (Some g)) (g_want g)).
      - lia.
      - exact Henv3.
      - reflexivity.
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc1. }
    intros pout st2 ms2 Hpost2.
    destruct Hpost2 as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                        F2 & fc2 & m5 & Ems2 & Hfc2 & Henv5 & Hfr5 & Hkp5 & HR5).
    subst ms2.
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0x90)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0x90)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    (* what malloc kept: the head, the frame, [in], and the regions kept since entry *)
    assert (Hag5 : agree_on m3 m5 file 136).
    { eapply keeps_agree; [exact Hkp5|]. eapply inside_K; [exact Hin_blk1| lia| lia]. }
    assert (Hhead5 := rw_cells_agree usegs m3 m5 file _ Hhead Hag5).
    assert (FR5 : rw_cells usegs m5 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs m3 m5 _ _ FR). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr5); [rewrite sp_minus by lia; lia| exact I]. }
    clear Hhead FR. rename Hhead5 into Hhead. rename FR5 into FR.
    assert (Hkp5' : keeps usegs (fp_of addr (owned dblocks iblocks (Some g))) m3 m5).
    { eapply keeps_sub; [exact Hkp5|]. intros x Hx Ho. apply Hx. cbn [fp_of map outside] in Ho.
      destruct Ho as [_ Ho]. exact Ho. }
    assert (HkS5 : keeps usegs (init_ks g) m m5).
    { eapply keeps_trans; [exact HkS3|]. eapply keeps_sub; [exact Hkp5'| exact HKS_O]. }
    assert (Hkpi5 : keeps usegs [(addr pi, addr pi + g_want g * 2)] m2 m5).
    { eapply keeps_trans; [exact Hkpi3|]. eapply keeps_incl; [exact Hkp5|].
      intros iv [E|[]]. subst iv. left. reflexivity. }
    pose proof (Lmi _ _ _ _ _ _ _ Henv5) as Hmi5.
    pose proof (Lmono _ _ _ _ _ _ _ [] [] Hf3 Hspm (fun x H => H)) as Hf3'.
    pose proof (Lmono _ _ _ _ _ _ _ [] [] Hfr5 Hspm (fun x H => H)) as Hf5.
    pose proof (munch_refl [(file, file + 136)] m5) as MU5. pose proof (wmono_refl usegs m5) as WM5.
    destruct pout as [po|].
    2: { (* malloc NULL: free(in), gz_error(Z_MEM_ERROR, "out of memory"), -1 *)
      cbn in HR5. subst b0. rewrite gbind_mbind.
      unfold implM. apply impl_from_evt.
      zstep.
      assert (Eb : Z_to_le_bytes 8 0 = cbytes (C8 (Z_to_bv 64 0))) by (vm_compute; reflexivity).
      rewrite Eb.
      destruct (store_cell usegs m5 file _ 56 _ (C8 (Z_to_bv 64 0)) [(file, file + 136)] Hhead eq_refl eq_refl I Hmi5)
        as (Hhead6 & MU6 & WM6 & Hmi6); [cbn; left; lia|].
      assert (FR6 := rw_cells_frame usegs m5 _ _ (file + Z.of_nat 56) (cbytes (C8 (Z_to_bv 64 0))) FR
                       ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)).
      remember (write_to_mem m5 (wa (file + Z.of_nat 56)) (cbytes (C8 (Z_to_bv 64 0)))) as m6 eqn:Em6.
      cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in Hhead6.
      clear Hhead FR. rename Hhead6 into Hhead. rename FR6 into FR.
      zstep. first [if_lit | idtac].
      zstep. zstep.
      destruct (Lown c st2 m5 m6 _ (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo Henv5) as [Henv6 Hf6].
      { eapply munch_weaken; [| exact MU6]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_blk1 Hx). lia. }
      { exact WM6. }
      { exact Hmi6. }
      ileave. eapply implM_bind.
      { eapply (Hfree [] (owned dblocks iblocks (Some g)) pi (g_want g * 2)).
        - exact Henv6.
        - reflexivity.
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc2. }
      intros [] st3 ms3 Hpost3.
      destruct Hpost3 as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 &
                          F3 & fc3 & m7 & Ems3 & Hfc3 & Henv7 & Hfr7 & Hkp7 & _).
      subst ms3.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0x118)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0x118)%Z)) by (apply bv_eq; vm_compute; reflexivity).
      assert (Hag7 : agree_on m6 m7 file 136).
      { eapply keeps_agree; [exact Hkp7|]. eapply inside_K; [exact Hin_blk| lia| lia]. }
      assert (Hhead7 := rw_cells_agree usegs m6 m7 file _ Hhead Hag7).
      assert (FR7 : rw_cells usegs m7 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
      { apply (rw_cells_agree usegs m6 m7 _ _ FR). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr7); [rewrite sp_minus by lia; lia| exact I]. }
      clear Hhead FR. rename Hhead7 into Hhead. rename FR7 into FR.
      assert (HkS7 : keeps usegs (init_ks g) m m7).
      { eapply keeps_trans; [exact HkS5|]. eapply keeps_trans.
        - eapply disj_all_keeps; [exact MU6| exact WM6| exact HKS_head].
        - eapply keeps_sub; [exact Hkp7| exact HKS_O]. }
      pose proof (Lmi _ _ _ _ _ _ _ Henv7) as Hmi7.
      pose proof (Lmono _ _ _ _ _ _ _ [] [] Hf6 Hspm (fun x H => H)) as Hf6'.
      pose proof (Lmono _ _ _ _ _ _ _ [] [] Hfr7 Hspm (fun x H => H)) as Hf7.
      unfold keep in Kzs. rewrite Hfile in Kzs, Hz.
      destruct (init_keep_facts m m7 g inp outp ni ti to no ao p1 p2
                  (keeps_incl usegs _ _ _ _ HkS7 ltac:(unfold init_ks; apply incl_appl, incl_refl)) Kzs Hmem Hz Hz0)
        as (Hzs7 & Hz7 & Hpath7).
      unfold implM. apply impl_from_evt. zstep. zstep. zstep.
      ileave.
      eapply TAIL.
      + exact Egi.
      + exact Hout0.
      + apply bv_eq. vm_compute. reflexivity.
      + exact Hfc3.
      + exact Hmi7.
      + exact Henv7.
      + exact (Ltrans _ _ _ _ _ _ _ _ _ Hf1 (Ltrans _ _ _ _ _ _ _ _ _ Hf2 (Ltrans _ _ _ _ _ _ _ _ _ Hf3'
                (Ltrans _ _ _ _ _ _ _ _ _ Hf5 (Ltrans _ _ _ _ _ _ _ _ _ Hf6' Hf7))))).
      + exact FR.
      + rewrite <- Hfile. exact Hhead.
      + exact Hzs7.
      + exact Hz7.
      + exact Hpath7. }
    (* malloc gave [out]: deflateInit2_(strm, level, 8, 31, 8, strategy, "1.3.1", 112) *)
    cbn in HR5. destruct HR5 as (Eb0 & Hpo_pos & Hpo_hi & Hpo_wr & (bso & Hbso_len & Hbso) & Hpo_sep). subst b0.
    rewrite gbind_mbind.
    apply (implM_gfresh_bind po (g_want g) _ st2 _ _ (map bv_unsigned bso)).
    { cbn [ms_mem MS]. rewrite gz_bytes_unsigned. exact Hbso. }
    { unfold zlen. rewrite length_map. lia. }
    { apply unsigned_bytes_range. }
    set (go := set_out {| b_ptr := Some po; b_data := map bv_unsigned bso |} gi).
    assert (Ego : same_but_bufs go g) by (repeat split).
    change (g_level go) with (g_level g). change (g_strategy go) with (g_strategy g).
    pose proof (keep_intro _ Hbso) as Kbso. clear Hbso.
    rewrite gbind_mbind.
    unfold implM. apply impl_from_evt.
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m6 end.
    zstep. br K3.
    zstep. zstep. rewrite sx32_wz by lia. zstep. rewrite sx32_wz by lia.
    (* the z_stream as deflateInit2_ wants it: zalloc, zfree, opaque cleared *)
    assert (HkS6 : keeps usegs (init_ks g) m m6).
    { eapply keeps_trans; [exact HkS5|]. eapply disj_all_keeps; [exact MU5| exact WM5| exact HKS_head]. }
    unfold keep in Kzs. rewrite Hfile in Kzs, Hz.
    destruct (init_keep_facts m m6 g inp outp ni ti to no ao p1 p2
                (keeps_incl usegs _ _ _ _ HkS6 ltac:(unfold init_ks; apply incl_appl, incl_refl)) Kzs Hmem Hz Hz0)
      as (Hzs6 & [j Hj6] & Hpath6).
    rewrite <- Hfile in Hzs6, Hj6. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hzs6, Hj6.
    replace (file + 136 + 48) with (file + 184) in Hj6 by lia.
    pose proof (rw_cells_bound usegs _ _ _ Hj6) as Hjb. cbn in Hjb.
    pose proof (proj1 (proj1 Hj6)) as Hjl. cbn [cells_wf cell_wf] in Hjl. destruct Hjl as [Hjl _].
    apply (rw_cells_split_CB usegs m6 (file + 184) [] 64 j [] [8; 8; 8; 8; 8; 24]%nat) in Hj6; [| reflexivity].
    cbn [app mk_CB_cells] in Hj6.
    assert (Eb : Z_to_le_bytes 8 0 = cbytes (C8 (Z_to_bv 64 0))) by (vm_compute; reflexivity).
    zstep. rewrite Eb.
    destruct (store_cell usegs m6 (file + 184) _ 16 _ (C8 (Z_to_bv 64 0)) [(file, file + 248)] Hj6 eq_refl eq_refl I Hmi5)
      as (Hj7 & MU7 & WM7 & Hmi7); [cbn; left; lia|].
    carry_frame Hhead (file + 184 + Z.of_nat 16) (cbytes (C8 (Z_to_bv 64 0))).
    carry_frame FR (file + 184 + Z.of_nat 16) (cbytes (C8 (Z_to_bv 64 0))).
    carry_frame Hzs6 (file + 184 + Z.of_nat 16) (cbytes (C8 (Z_to_bv 64 0))).
    remember (write_to_mem m6 (wa (file + 184 + Z.of_nat 16)) (cbytes (C8 (Z_to_bv 64 0)))) as m7 eqn:Em7.
    cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in Hj7.
    clear Hj6. rename Hj7 into Hj6.
    zstep. rewrite Eb.
    destruct (store_cell usegs m7 (file + 184) _ 24 _ (C8 (Z_to_bv 64 0)) [(file, file + 248)] Hj6 eq_refl eq_refl I Hmi7)
      as (Hj8 & MU8 & WM8 & Hmi8); [cbn; left; lia|].
    carry_frame Hhead (file + 184 + Z.of_nat 24) (cbytes (C8 (Z_to_bv 64 0))).
    carry_frame FR (file + 184 + Z.of_nat 24) (cbytes (C8 (Z_to_bv 64 0))).
    carry_frame Hzs6 (file + 184 + Z.of_nat 24) (cbytes (C8 (Z_to_bv 64 0))).
    remember (write_to_mem m7 (wa (file + 184 + Z.of_nat 24)) (cbytes (C8 (Z_to_bv 64 0)))) as m8 eqn:Em8.
    cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in Hj8.
    clear Hj6. rename Hj8 into Hj6.
    zstep. rewrite Eb.
    destruct (store_cell usegs m8 (file + 184) _ 32 _ (C8 (Z_to_bv 64 0)) [(file, file + 248)] Hj6 eq_refl eq_refl I Hmi8)
      as (Hj9 & MU9 & WM9 & Hmi9); [cbn; left; lia|].
    carry_frame Hhead (file + 184 + Z.of_nat 32) (cbytes (C8 (Z_to_bv 64 0))).
    carry_frame FR (file + 184 + Z.of_nat 32) (cbytes (C8 (Z_to_bv 64 0))).
    carry_frame Hzs6 (file + 184 + Z.of_nat 32) (cbytes (C8 (Z_to_bv 64 0))).
    remember (write_to_mem m8 (wa (file + 184 + Z.of_nat 32)) (cbytes (C8 (Z_to_bv 64 0)))) as m9 eqn:Em9.
    cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in Hj9.
    clear Hj6. rename Hj9 into Hj6.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* deflateInit2_'s stream: the public cells, then msg, state, zalloc, zfree, opaque cleared, the rest *)
    assert (Hl1 : length (firstn 8 j) = 8%nat) by (rewrite firstn_length; lia).
    assert (Hl2 : length (firstn 8 (skipn 8 j)) = 8%nat) by (rewrite firstn_length, skipn_length; lia).
    apply (rw_cells_cb8_c8 usegs m9 (file + 184) [] _ _ Hl1) in Hj6. cbn [app] in Hj6.
    apply (rw_cells_cb8_c8 usegs m9 (file + 184) [_] _ _ Hl2) in Hj6. cbn [app] in Hj6.
    assert (E176 : file + 184 = file + 136 + Z.of_nat (cells_size (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)))
      by (rewrite zs_head_size; unfold ZSTREAM_PUB; cbn; lia).
    rewrite E176 in Hj6.
    pose proof (rw_cells_app_intro usegs _ _ _ _ Hzs6 Hj6) as Hstrm.
    (* [env] across the stores, all inside the state block *)
    assert (MU59 : munch [(file, file + 248)] m5 m9).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU5]|].
      - intros x [Hx _]. split; [lia| exact I].
      - eapply munch_trans; [exact MU7|]. eapply munch_trans; [exact MU8| exact MU9]. }
    assert (WM59 : wmono usegs m5 m9).
    { eapply wmono_trans; [exact WM5|]. eapply wmono_trans; [exact WM7|]. eapply wmono_trans; [exact WM8| exact WM9]. }
    assert (Hin_blk2 : In (file, file + 248)
                          (fp_of addr ((po, g_want g) :: (pi, g_want g * 2) :: owned dblocks iblocks (Some g))))
      by (right; right; exact Hin_blk).
    destruct (Lown c st2 m5 m9 _ (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo Henv5) as [Henv9 Hf9].
    { eapply munch_weaken; [| exact MU59]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_blk2 Hx). lia. }
    { exact WM59. }
    { exact Hmi9. }
    pose proof Hpo_sep as Hposf. cbn [fp_of map owned gz_allocs] in Hposf. apply Forall_inv_tail, Forall_inv in Hposf.
    cbn [fst snd] in Hposf. rewrite <- Hfile in Hposf. unfold GZ_STATE_SIZE in Hposf.
    cbn [fst snd] in Hpdisj.
    ileave. eapply implM_bind.
    { eapply (Hdinit ((po, g_want g) :: (pi, g_want g * 2) :: owned dblocks iblocks (Some g)) (file + 136)
                ni (s_ain (g_strm g)) ti no ao to (g_level g) (g_strategy g) p1 p2 _ _ _
                ((file, file + 136) :: fp_of addr ((po, g_want g) :: (pi, g_want g * 2)
                                                    :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g))).
      - unfold in_int. lia.
      - unfold in_int. lia.
      - lia.
      - (* the stream's alignment: the state block is owned, so 16-aligned; 1.4: the stream at + 136 is 8-aligned *)
        assert (Hin_self : In (file, file + GZ_STATE_SIZE)
                  (fp_of addr ((po, g_want g) :: (pi, g_want g * 2) :: owned dblocks iblocks (Some g))))
          by (right; right; cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Hfile; reflexivity).
        pose proof (Halign _ _ _ _ _ _ _ Henv9) as Hal. rewrite Forall_forall in Hal.
        specialize (Hal _ Hin_self). cbn [fst] in Hal.
        apply Z.mod_divide in Hal; [| lia]. destruct Hal as [k Hk]. rewrite Hk.
        replace (k * 16 + 136) with ((2 * k + 17) * 8) by lia. apply Z.mod_mul. lia.
      - unfold disj_all, ZSTREAM_SIZE.
        apply Forall_cons; [cbn [fst snd disjoint_from]; split; [lia| exact I]|].
        cbn [fp_of map].
        apply Forall_cons; [cbn [fst snd disjoint_from]; split; [lia| exact I]|].
        apply Forall_cons; [cbn [fst snd disjoint_from]; split; [lia| exact I]|].
        apply Forall_cons; [cbn [fst snd disjoint_from]; split; [lia| exact I]|].
        refine (disj_all_shrink _ _ (file + 136) (file + 136 + 112) _ Hdm' _ _); lia.
      - apply Forall_cons; [| apply Forall_nil].
        exists file, (file + GZ_STATE_SIZE). split; [| cbn [fst snd]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE; lia].
        right. right. cbn [owned gz_allocs fp_of map fst snd]. left. rewrite Hfile. reflexivity.
      - exact Henv9.
      - split; [exact Hstrm|].
        repeat (split; [first [reflexivity | (rewrite gzw_wz; reflexivity) | (apply bv_eq; vm_compute; reflexivity)]|]).
        (* every kept interval is owned *)
        unfold kx_off. apply Forall_cons.
        { left. apply Forall_cons; [| apply Forall_nil]. exists file, (file + GZ_STATE_SIZE).
          split; [| cbn [fst snd]; unfold GZ_STATE_SIZE; lia].
          right. right. cbn [owned gz_allocs fp_of map fst snd]. left. rewrite Hfile. reflexivity. }
        cbn [fp_of map fst snd].
        apply Forall_cons.
        { left. apply Forall_cons; [| apply Forall_nil]. exists (addr po), (addr po + g_want g).
          split; [left; reflexivity| cbn [fst snd]; lia]. }
        apply Forall_cons.
        { left. apply Forall_cons; [| apply Forall_nil]. exists (addr pi), (addr pi + g_want g * 2).
          split; [right; left; reflexivity| cbn [fst snd]; lia]. }
        apply Forall_cons.
        { left. apply Forall_cons; [| apply Forall_nil].
          exists (addr (fst (g_path g))), (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)).
          split; [| cbn [fst snd]; lia]. right. right. cbn [owned gz_allocs fp_of map]. right.
          apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path. }
        unfold msg_allocs. destruct (g_msg g) as [[q cs]|] eqn:Em; cbn [map fst snd]; [| apply Forall_nil].
        apply Forall_cons; [| apply Forall_nil]. left. apply Forall_cons; [| apply Forall_nil].
        exists (addr q), (addr q + (zlen cs + 1)). split; [| cbn [fst snd]; lia]. right. right. cbn [owned gz_allocs fp_of map]. right.
        apply (in_fp addr _ (q, zlen cs + 1)). apply (in_owned_msg _ _ _ _ _ Em).
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc2. }
    intros r st4 ms4 Hpost4.
    destruct Hpost4 as (x0 & x1 & x2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & x3 & x4 & x5 & x6 &
                        F4 & fc4 & m10 & Ems4 & Hfc4 & Henv10 & Hfr10 & Hkp10 & HR10).
    subst ms4.
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0xcc)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0xcc)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    assert (Hag10 : agree_on m9 m10 file 136) by (eapply keeps_agree_iv; [exact Hkp10| left; reflexivity| lia| lia]).
    assert (Hhead10 := rw_cells_agree usegs m9 m10 file _ Hhead Hag10).
    assert (FR10 : rw_cells usegs m10 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs m9 m10 _ _ FR). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr10); [rewrite sp_minus by lia; lia| exact I]. }
    clear Hhead FR. rename Hhead10 into Hhead. rename FR10 into FR.
    pose proof (Lmi _ _ _ _ _ _ _ Henv10) as Hmi10.
    pose proof (Lmono _ _ _ _ _ _ _ [] [] Hf9 Hspm (fun x H => H)) as Hf9'.
    pose proof (Lmono _ _ _ _ _ _ _ [] [] Hfr10 Hspm (fun x H => H)) as Hf10.
    (* the path since the stream was set up: outside the state block, kept by deflateInit2_ *)
    assert (MU69 : munch [(file, file + 248)] m6 m9).
    { eapply munch_trans; [exact MU7|]. eapply munch_trans; [exact MU8| exact MU9]. }
    assert (WM69 : wmono usegs m6 m9).
    { eapply wmono_trans; [exact WM7|]. eapply wmono_trans; [exact WM8| exact WM9]. }
    assert (Hpath10 : u8arr usegs m10 (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))).
    { assert (Hkp : keeps usegs [(addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))] m6 m10).
      { eapply keeps_trans.
        - eapply disj_all_keeps; [exact MU69| exact WM69|]. apply Forall_cons; [| apply Forall_nil].
          cbn [fst snd disjoint_from]. split; [lia| exact I].
        - eapply keeps_incl; [exact Hkp10|]. intros iv [E|[]]. subst iv. right; right; right; left; reflexivity. }
      apply (u8arr_agree usegs m6 m10 _ _ Hpath6). eapply keeps_agree_iv; [exact Hkp| left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    destruct r as [d|rc].
    + (* deflateInit2_ succeeded: next_in = NULL, size = want, next_out = out, avail_out = want, x.next = out *)
      destruct HR10 as (Ee0 & Htin & Htout & (p1' & p2' & Hzs10) & Hzrd10 & Hdd & Hdr & Hdf). subst e0.
      rewrite gret_mret. apply implM_ret. unfold zs_head in Hzs10.
      rewrite gzw_wz.
      zstep. first [if_lit | idtac].
      zstep. zstep. rewrite sx32_wz by lia. zstep. rewrite Hd0, sx32_wz by lia.
      zstep. rewrite Eb.
      destruct (store_cell usegs m10 (file + 136) _ 0 _ (C8 (Z_to_bv 64 0)) [(file, file + 184)] Hzs10 eq_refl eq_refl I
                  Hmi10) as (Hzs11 & MU11 & WM11 & Hmi11); [cbn; left; lia|].
      carry_frame Hhead (file + 136 + Z.of_nat 0) (cbytes (C8 (Z_to_bv 64 0))).
      carry_frame FR (file + 136 + Z.of_nat 0) (cbytes (C8 (Z_to_bv 64 0))).
      remember (write_to_mem m10 (wa (file + 136 + Z.of_nat 0)) (cbytes (C8 (Z_to_bv 64 0)))) as m11 eqn:Em11.
      cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in Hzs11.
      clear Hzs10. rename Hzs11 into Hzs10.
      zstep. zstep. first [if_lit | idtac]. zstep. zstep. zstep. zstep. zstep.
      zstep. zstep. zstep. zstep.
      (* the handle at the end: [env], the frame, then each block's bytes carried to here *)
      rename m4 into mF.
      assert (Hin_blk3 : In (file, file + 248)
                            (fp_of addr (((po, g_want g) :: (pi, g_want g * 2) :: owned dblocks iblocks (Some g))
                                         ++ dblocks d))).
      { unfold fp_of in *. rewrite map_app. apply in_or_app. left. exact Hin_blk2. }
      destruct (Lown c st4 m10 mF _ (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo Henv10) as [HenvF HfF].
      { eapply munch_weaken; [| exact MU11]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_blk3 Hx). lia. }
      { exact WM11. }
      { exact Hmi11. }
      pose proof (Lmono _ _ _ _ _ _ _ [] [] HfF Hspm (fun x H => H)) as HfF'.
      assert (Hm10F : disj_all [(file, file + 184)] [(addr pi, addr pi + g_want g * 2)]
                      /\ disj_all [(file, file + 184)] [(addr po, addr po + g_want g)]
                      /\ disj_all [(file, file + 184)]
                           [(addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]).
      { split; [|split]; (apply Forall_cons; [| apply Forall_nil]); cbn [fst snd disjoint_from]; split; lia || exact I. }
      destruct Hm10F as (DpiF & DpoF & DpathF).
      (* [in]: bytes at m2, writable at m3; kept by malloc, the stores, deflateInit2_ *)
      assert (Hin3 : u8arr usegs m3 (addr pi) bsm).
      { split; [| rewrite Hbsm_len; exact Hpi_wr]. unfold keep in Kbsm.
        apply (bytes_at_agree usegs m2 m3 _ _ Kbsm). eapply keeps_agree_iv; [exact Hkpi3| left; reflexivity| lia| lia]. }
      assert (HinF : u8arr usegs mF (addr pi) bsm).
      { apply (u8arr_agree usegs m3 mF _ _ Hin3).
        assert (Hk : keeps usegs [(addr pi, addr pi + g_want g * 2)] m3 mF).
        { eapply keeps_trans; [eapply keeps_incl; [exact Hkp5| intros iv [E|[]]; subst iv; left; reflexivity]|].
          eapply keeps_trans; [eapply disj_all_keeps; [exact MU5| exact WM5|]|].
          { refine (disj_all_shrink _ _ file (file + 136) _ DpiF _ _); lia. }
          eapply keeps_trans; [eapply disj_all_keeps; [exact MU69| exact WM69|]|].
          { apply Forall_cons; [| apply Forall_nil]. cbn [fst snd disjoint_from]. split; [lia| exact I]. }
          eapply keeps_trans; [eapply keeps_incl; [exact Hkp10|]|].
          { intros iv [E|[]]. subst iv. right; right; left. reflexivity. }
          eapply disj_all_keeps; [exact MU11| exact WM11| exact DpiF]. }
        eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia| lia]. }
      (* [out]: bytes at m5, writable at m6 *)
      assert (Hout6 : u8arr usegs m6 (addr po) bso).
      { split; [| rewrite Hbso_len; exact Hpo_wr]. unfold keep in Kbso.
        eapply bytes_at_transport; [exact Kbso| exact MU5|]. cbn [disjoint_from]. rewrite Hbso_len. split; [lia| exact I]. }
      assert (HoutF : u8arr usegs mF (addr po) bso).
      { apply (u8arr_agree usegs m6 mF _ _ Hout6).
        assert (Hk : keeps usegs [(addr po, addr po + g_want g)] m6 mF).
        { eapply keeps_trans; [eapply disj_all_keeps; [exact MU69| exact WM69|]|].
          { apply Forall_cons; [| apply Forall_nil]. cbn [fst snd disjoint_from]. split; [lia| exact I]. }
          eapply keeps_trans; [eapply keeps_incl; [exact Hkp10|]|].
          { intros iv [E|[]]. subst iv. right; left. reflexivity. }
          eapply disj_all_keeps; [exact MU11| exact WM11| exact DpoF]. }
        eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia| lia]. }
      (* the path at m10, the message since entry *)
      assert (HpathF : u8arr usegs mF (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))).
      { apply (u8arr_agree usegs m10 mF _ _ Hpath10).
        eapply keeps_agree_iv; [eapply disj_all_keeps; [exact MU11| exact WM11| exact DpathF]| left; reflexivity| lia|].
        unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
      assert (HkmF : keeps usegs (fp_of addr (msg_allocs g)) m mF).
      { eapply keeps_trans; [exact (keeps_incl usegs _ _ _ _ HkS5 ltac:(unfold init_ks; apply incl_appr, incl_refl))|].
        eapply keeps_trans; [eapply disj_all_keeps; [exact MU5| exact WM5|]|].
        { refine (disj_all_shrink _ _ file (file + 136) _ Hdm' _ _); lia. }
        eapply keeps_trans; [eapply disj_all_keeps; [exact MU69| exact WM69| exact Hdm']|].
        eapply keeps_trans; [eapply keeps_incl; [exact Hkp10|]|].
        { intros iv Hiv. cbn [fp_of map]. right; right; right; right. exact Hiv. }
        eapply disj_all_keeps; [exact MU11| exact WM11|].
        refine (disj_all_shrink _ _ file (file + 184) _ Hdm' _ _); lia. }
      pose proof (msg_keep_fact m mF g inp outp ni HkmF Hmem) as HmsgF.
      (* the stream's state: deflateInit2_ left it, the stores missed its private part and blocks *)
      assert (HzrdF : zrd true mF (file + 136) d).
      { eapply (Hzrd_frame _ [(file, file + 184)] m10 mF (file + 136) d Hzrd10 MU11 WM11).
        - cbn [disjoint_from]. unfold ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia| exact I].
        - refine (Forall_impl _ _ Hdf). intros iv Hiv. apply Forall_inv_tail, Forall_inv_tail, Forall_inv in Hiv.
          cbn [fp_of map owned gz_allocs fst snd] in Hiv. rewrite <- Hfile in Hiv. unfold GZ_STATE_SIZE in Hiv.
          cbn [disjoint_from]. split; [lia| exact I]. }
      destruct (init_ok_rel mF g pi bsm po bso d nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2'
                  Hfields Hdisj Hrng Hgok Hs0 Hain Hz0 Hmode Hd0 Hbsm_len Hpi_pos Hpi_hi Hpi_sep Hbso_len Hpo_pos Hpo_hi
                  Hpo_sep Hdd Hdr Hdf Htin Htout ltac:(rewrite <- Hfile; exact Hhead)
                  ltac:(rewrite <- Hfile; exact Hzs10) ltac:(rewrite <- Hfile; exact HzrdF)
                  HinF HoutF HpathF HmsgF) as [Hrel Hokr].
      apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
      split; [exact Hfc4|].
      split.
      { cbn [fst].
        change (env c st4 mF (owned dblocks iblocks
                  (Some (init_ok_handle g pi (map bv_unsigned bsm) po (map bv_unsigned bso) d))) sp tp lo).
        eapply (Lpop c st4 mF _ sp (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo s m _).
        - eapply Lperm; [| exact HenvF]. cbv beta iota. rewrite (owned_size0 g Hs0 Hz0). cbn [owned]. unfold gz_allocs.
          rewrite gz_owned_ok by lia. unfold init_ok_handle. cbn [set_xnext set_nout set_aout set_size set_z set_out
            set_in set_x set_strm g_self].
          assert (Hzl : zlen (map bv_unsigned bsm) = g_want g * 2) by (unfold zlen; rewrite length_map; lia).
          assert (Hzo : zlen (map bv_unsigned bso) = g_want g) by (unfold zlen; rewrite length_map; lia).
          rewrite Hzl, Hzo. cbn [app].
          eapply perm_trans; [apply perm_swap|]. eapply perm_trans; [apply perm_skip, perm_swap|]. apply perm_swap.
        - exact Henv.
        - exact Hspm.
        - rewrite sp_minus by lia. pose proof (stk_of_rw_cells usegs _ _ _ FR) as HsF. cbn in HsF.
          change (Z.of_nat 16) with 16 in HsF.
          replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in HsF by lia. exact HsF. }
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf1 (Ltrans _ _ _ _ _ _ _ _ _ Hf2 (Ltrans _ _ _ _ _ _ _ _ _ Hf3'
                (Ltrans _ _ _ _ _ _ _ _ _ Hf5 (Ltrans _ _ _ _ _ _ _ _ _ Hf9' (Ltrans _ _ _ _ _ _ _ _ _ Hf10 HfF'))))))|].
      split; [apply keeps_nil|].
      unfold res_w, res_int. cbn [fst snd].
      split; [| split; [left; split; [reflexivity| cbn; lia]| cbn; try rewrite Hd0; repeat split; first [reflexivity | (unfold size_want; right; reflexivity)]]].
      split; [| split; [unfold fresh_ok; split; [intros Hsz; exfalso; revert Hsz; cbn; lia| intros Hdirx; first [exfalso; apply Hdirx; cbn; exact Hd0 | cbn; split; [exact (Hout0 Hd)| exact Hz0]]]| split; [exact Hmsgok| unfold out_ok; intros _; cbn; lia]]].
      split; [rewrite gzw_wz; reflexivity|].
      change (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks st4 mF file
                (Some (init_ok_handle g pi (map bv_unsigned bsm) po (map bv_unsigned bso) d))).
      split.
      * split; [exact Hfile| rewrite Hfile; exact Hrel].
      * intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hokr| split; [lia| unfold GZ_STATE_SIZE; lia]].
    + (* deflateInit2_ failed: free(out), free(in), gz_error(Z_MEM_ERROR, "out of memory"), -1 *)
      destruct HR10 as (Ee0 & Hrc & Hrci & Hzs10 & Hz10). subst e0.
      unfold Z_OK in Hrc. unfold in_int in Hrci.
      rewrite gbind_mbind. unfold implM. apply impl_from_evt.
      rewrite gzw_wz.
      zstep. br K4.
      zstep. zstep.
      ileave. eapply implM_bind.
      { eapply (Hfree [] ((pi, g_want g * 2) :: owned dblocks iblocks (Some g)) po (g_want g)).
        - exact Henv10.
        - reflexivity.
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc4. }
      intros [] st5 ms5 Hpost5.
      destruct Hpost5 as (y0 & y1 & y2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & y3 & y4 & y5 & y6 &
                          F5 & fc5 & m11 & Ems5 & Hfc5 & Henv11 & Hfr11 & Hkp11 & _).
      subst ms5.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0xd8)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0xd8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
      assert (Hag11 : agree_on m10 m11 file 136).
      { eapply keeps_agree; [exact Hkp11|]. eapply inside_K; [exact Hin_blk1| lia| lia]. }
      assert (Hhead11 := rw_cells_agree usegs m10 m11 file _ Hhead Hag11).
      assert (FR11 : rw_cells usegs m11 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
      { apply (rw_cells_agree usegs m10 m11 _ _ FR). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr11); [rewrite sp_minus by lia; lia| exact I]. }
      clear Hhead FR. rename Hhead11 into Hhead. rename FR11 into FR.
      assert (Hk11 : keeps usegs (init_keep g) m10 m11).
      { eapply keeps_sub; [exact Hkp11|]. intros x Hx Ho. apply (Hkeep_O x Hx). cbn [fp_of map outside app] in Ho.
        destruct Ho as [_ Ho]. exact Ho. }
      pose proof (Lmono _ _ _ _ _ _ _ [] [] Hfr11 Hspm (fun x H => H)) as Hf11.
      rewrite gbind_mbind. unfold implM. apply impl_from_evt.
      zstep. zstep.
      ileave. eapply implM_bind.
      { eapply (Hfree [] (owned dblocks iblocks (Some g)) pi (g_want g * 2)).
        - exact Henv11.
        - reflexivity.
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc5. }
      intros [] st6 ms6 Hpost6.
      destruct Hpost6 as (z0 & z1 & z2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & z3 & z4 & z5 & z6 &
                          F6 & fc6 & m12 & Ems6 & Hfc6 & Henv12 & Hfr12 & Hkp12 & _).
      subst ms6.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0xe0)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_init + 0xe0)%Z)) by (apply bv_eq; vm_compute; reflexivity).
      assert (Hag12 : agree_on m11 m12 file 136).
      { eapply keeps_agree; [exact Hkp12|]. eapply inside_K; [exact Hin_blk| lia| lia]. }
      assert (Hhead12 := rw_cells_agree usegs m11 m12 file _ Hhead Hag12).
      assert (FR12 : rw_cells usegs m12 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
      { apply (rw_cells_agree usegs m11 m12 _ _ FR). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr12); [rewrite sp_minus by lia; lia| exact I]. }
      clear Hhead FR. rename Hhead12 into Hhead. rename FR12 into FR.
      assert (Hk12' : keeps usegs (init_keep g) m11 m12) by (eapply keeps_sub; [exact Hkp12| exact Hkeep_O]).
      pose proof (Lmi _ _ _ _ _ _ _ Henv12) as Hmi12.
      pose proof (Lmono _ _ _ _ _ _ _ [] [] Hfr12 Hspm (fun x H => H)) as Hf12.
      rewrite Hfile in Hzs10, Hz10. unfold ZSTREAM_PUB in Hz10.
      destruct (init_keep_carry m10 m12 g ni ti to no ao p1 p2 (keeps_trans usegs _ _ _ _ Hk11 Hk12')
                  ltac:(exact Hzs10) ltac:(unfold GZ_OFF_STRM, ZSTREAM_PUB; exact Hz10) Hpath10)
        as (Hzs12 & Hz12 & Hpath12).
      unfold implM. apply impl_from_evt.
      zstep. zstep. zstep.
      ileave.
      eapply TAIL.
      * exact Ego.
      * intros Hdn; exfalso; exact (Hdn Hd0).
      * apply bv_eq. vm_compute. reflexivity.
      * exact Hfc6.
      * exact Hmi12.
      * exact Henv12.
      * exact (Ltrans _ _ _ _ _ _ _ _ _ Hf1 (Ltrans _ _ _ _ _ _ _ _ _ Hf2 (Ltrans _ _ _ _ _ _ _ _ _ Hf3'
                (Ltrans _ _ _ _ _ _ _ _ _ Hf5 (Ltrans _ _ _ _ _ _ _ _ _ Hf9' (Ltrans _ _ _ _ _ _ _ _ _ Hf10
                (Ltrans _ _ _ _ _ _ _ _ _ Hf11 Hf12))))))).
      * exact FR.
      * rewrite <- Hfile. exact Hhead.
      * exact Hzs12.
      * exact Hz12.
      * exact Hpath12.
  - (* direct write: no [out], no stream; size = want, 1.4: next_in = NULL; return 0 *)
    assert (Hd : g_direct g <> 0) by (intro E; apply K2; rewrite E; reflexivity).
    ileave. rewrite (proj2 (Z.eqb_neq _ _) Hd).
    rewrite gret_mret. apply implM_ret.
    zstep. zstep. rewrite sx32_wz by lia. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m3d end.
    (* what the size store kept since entry: the stream, the path, the message *)
    assert (HkS3 : keeps usegs (init_ks g) m m3d).
    { eapply keeps_trans; [exact HkS2|]. eapply disj_all_keeps; [exact MU2| exact WM2| exact HKS_head]. }
    assert (Hk3 : keeps usegs (init_keep g) m m3d)
      by exact (keeps_incl usegs _ _ _ _ HkS3 ltac:(unfold init_ks; apply incl_appl, incl_refl)).
    assert (Hkm : keeps usegs (fp_of addr (msg_allocs g)) m m3d)
      by exact (keeps_incl usegs _ _ _ _ HkS3 ltac:(unfold init_ks; apply incl_appr, incl_refl)).
    unfold keep in Kzs, Kbsm. rewrite Hfile in Kzs, Hz.
    destruct (init_keep_facts m m3d g inp outp ni ti to no ao p1 p2 Hk3 Kzs Hmem Hz Hz0) as (Hzs3 & [j3 Hz3] & Hpath3).
    pose proof (msg_keep_fact m m3d g inp outp ni Hkm Hmem) as Hmsg3.
    assert (Hin3 : u8arr usegs m3d (addr pi) bsm).
    { split; [| rewrite Hbsm_len; exact Hpi_wr].
      eapply bytes_at_transport; [exact Kbsm| exact MU2|].
      cbn [disjoint_from]. rewrite Hbsm_len. split; [lia| exact I]. }
    (* 1.4's sd zero,136(s0): next_in = NULL, the first cell of the stream's public part *)
    rewrite <- Hfile in Hzs3, Hz3. unfold GZ_OFF_STRM in Hzs3, Hz3. unfold ZSTREAM_PUB in Hz3. unfold zs_head in Hzs3.
    assert (Eb : Z_to_le_bytes 8 0 = cbytes (C8 (Z_to_bv 64 0))) by (vm_compute; reflexivity).
    zstep. rewrite Eb.
    destruct (store_cell usegs m3d (file + 136) _ 0 _ (C8 (Z_to_bv 64 0)) [(file + 136, file + 144)] Hzs3 eq_refl eq_refl I
                ltac:(eassumption)) as (Hzs4 & MU4 & WM4 & Hmi4); [cbn; left; lia|].
    carry_frame Hhead (file + 136 + Z.of_nat 0) (cbytes (C8 (Z_to_bv 64 0))).
    carry_frame FR (file + 136 + Z.of_nat 0) (cbytes (C8 (Z_to_bv 64 0))).
    carry_frame Hz3 (file + 136 + Z.of_nat 0) (cbytes (C8 (Z_to_bv 64 0))).
    remember (write_to_mem m3d (wa (file + 136 + Z.of_nat 0)) (cbytes (C8 (Z_to_bv 64 0)))) as m4 eqn:Em4.
    cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in Hzs4.
    assert (MU24 : munch [(file, file + 248)] m2 m4).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU2]|].
      - intros x [Hx _]. split; [lia| exact I].
      - eapply munch_weaken; [| exact MU4]. intros x [Hx _]. split; [lia| exact I]. }
    assert (WM24 : wmono usegs m2 m4) by (eapply wmono_trans; [exact WM2| exact WM4]).
    assert (MU34 : munch [(file, file + 248)] m3d m4).
    { eapply munch_weaken; [| exact MU4]. intros x [Hx _]. split; [lia| exact I]. }
    rename WM4 into WM34. clear MU4.
    assert (Ebd : bv_eqb (Z_to_bv 64 (g_direct g)) (Z_to_bv 64 0) = false).
    { unfold bv_eqb. apply Z.eqb_neq. rewrite !unsigned_lit_wrap. rewrite Z.mod_0_l by lia. intro E. apply Hd.
      apply (mod64_int_eq_l _ 0); [exact E| lia| lia]. }
    (* 1.4's sw a1,40(s0): size = want, after the next_in store *)
    zstep. rewrite ?sx32_wz by lia. rewrite ?Ebd. cbv iota.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => remember mm as m5 eqn:Em5 end.
    zstep. rewrite ?Ebd. cbv iota. zstep. zstep. zstep. zstep.
    destruct (Lown c st1 m2 m5 _ (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo Henv1) as [Henv4 Hf4].
    { eapply munch_weaken; [| exact MU24]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_blk1 Hx). lia. }
    { exact WM24. }
    { exact Hmi4. }
    pose proof (Lmono _ _ _ _ _ _ _ [] [] Hf4 Hspm (fun x H => H)) as Hf4'.
    pose proof (u8arr_transport usegs _ _ _ _ _ Hin3 MU34 WM34 ltac:(cbn [disjoint_from]; split; [lia| exact I])) as Hin4.
    (* the path and the message: outside the state block, so kept by the two stores *)
    assert (Hpath4 : u8arr usegs m5 (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))).
    { assert (Hkp : keeps usegs [(addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))] m3d m5).
      { eapply disj_all_keeps; [exact MU34| exact WM34|]. apply Forall_cons; [| apply Forall_nil].
        cbn [fst snd disjoint_from]. split; [lia| exact I]. }
      apply (u8arr_agree usegs m3d m5 _ _ Hpath3). eapply keeps_agree_iv; [exact Hkp| left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    assert (Hkm4 : keeps usegs (fp_of addr (msg_allocs g)) m3d m5).
    { eapply disj_all_keeps; [exact MU34| exact WM34| exact Hdm']. }
    assert (Hmsg4 : forall p bs, g_msg g = Some (p, bs) -> u8arr usegs m5 (addr p) (gz_bytes (bs ++ [0]))).
    { intros p bs Em. apply (u8arr_agree usegs m3d m5 _ _ (Hmsg3 p bs Em)).
      assert (Hinm : In (addr p, addr p + (zlen bs + 1)) (fp_of addr (msg_allocs g)))
        by (unfold msg_allocs; rewrite Em; left; reflexivity).
      apply (keeps_agree_iv usegs _ m3d m5 _ _ _ _ Hkm4 Hinm); [lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    assert (Hfields0 : gz_fields addr g inp outp nxt start skip 0 no how eof past rst ao).
    { destruct Hfields as (Hq1 & Hq2 & Hq3 & Hq4 & Hq5 & Hq6 & _ & Hq8 & Hq9).
      split; [exact Hq1|]. split; [exact Hq2|]. split; [exact Hq3|]. split; [exact Hq4|]. split; [exact Hq5|].
      split; [exact Hq6|]. split; [intros Ha; exfalso; exact (Ha Hain)|]. split; [exact Hq8|].
      (* P1 + P1d candidate: at size 0 the pin's left half is vacuous, its right half the entry's *)
      intros Hw. split; [intros Hsz; exfalso; exact (Hsz Hs0)| exact (proj2 (Hq9 Hw))]. }
    destruct (init_direct_rel m5 g pi bsm nxt inp outp start skip 0 no ti to how eof past rst ao pad0 pad1 p1 p2
                Hfields0 Hdisj Hrng Hgok Hs0 Hain Hz0 Hmode (Hout0 Hd) Hd Hbsm_len Hpi_pos Hpi_hi Hpi_sep
                ltac:(rewrite <- Hfile; exact Hhead) ltac:(rewrite <- Hfile; unfold GZ_OFF_STRM; exact Hzs4)
                ltac:(exists j3; rewrite <- Hfile; unfold GZ_OFF_STRM, ZSTREAM_PUB; exact Hz3) Hin4 Hpath4 Hmsg4 eq_refl)
      as [Hrel Hokr].
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc1|].
    split.
    { cbn [fst]. eapply (Lpop c st1 m5 _ sp (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo s m _).
      - eapply Lperm; [| exact Henv4]. subst gi. cbn [owned]. unfold gz_allocs.
        rewrite gz_owned_in by (exact Hs0 || exact (Hout0 Hd) || lia). cbn [set_size set_in g_self].
        assert (Hzl : zlen (map bv_unsigned bsm) = g_want g * 2) by (unfold zlen; rewrite length_map; lia).
        rewrite Hzl. apply perm_swap.
      - exact Henv.
      - exact Hspm.
      - rewrite sp_minus by lia. pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hs4. cbn in Hs4.
        change (Z.of_nat 16) with 16 in Hs4.
        replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hs4 by lia. exact Hs4. }
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf1 (Ltrans _ _ _ _ _ _ _ _ _ Hf2 Hf4'))|].
    split; [apply keeps_nil|].
    unfold res_w, res_int. cbn [fst snd].
    split; [| split; [left; split; [reflexivity| cbn; lia]| cbn; try rewrite Hd0; repeat split; first [reflexivity | (unfold size_want; right; reflexivity)]]].
    split; [| split; [unfold fresh_ok; split; [intros Hsz; exfalso; revert Hsz; cbn; lia| intros Hdirx; first [exfalso; apply Hdirx; cbn; exact Hd0 | cbn; split; [exact (Hout0 Hd)| exact Hz0]]]| split; [exact Hmsgok| unfold out_ok, comp_live; intros (_ & _ & Hdg); exfalso; exact (Hd Hdg)]]].
    split; [rewrite gzw_wz; reflexivity|].
    split.
    + split; [exact Hfile| rewrite Hfile; exact Hrel].
    + intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hokr| split; [lia| unfold GZ_STATE_SIZE; lia]].
Qed.

End Init.

(* zlib 1.4 (S6 2026-11-13): GzU.UGzCompE, the UBSan (MU) twin of the plain 1.4 GzP/GzCompE (0947046f1eef). Made
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
   from a three-way merge (MINE = plain GzP/GzCompE, BASE = plain GzP/GzComp 367839729a57, THEIRS = the green
   GzU/UGzComp f492edf04213): the walk rows GzCompE shares with GzComp are UGzComp's (MU's pcs, registers and
   UBSan steps); the E-only rows are taken to MU by hand (pcs by the plain / UBSan listing of gz_comp, 0x17304 ->
   0x17730; UBSan: flush in s2, strm / the result in s1, the direct loop's mask in s3 and errno's pointer in s2;
   UBSan's checks). strerror's keep variant is restated at MU's entry ([strerror_spec_ru]); the header below is
   the plain text's. *)
(** * GzP.GzCompE — gz_comp with lps's write answers on gzio_fuzzer's image (HNE-3     ,         2026-11-02;
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)
      GzP.GzComp's proof with write_spec_e: short writes advance and loop, a failed write is gz_error(Z_ERRNO,
      strerror(errno)) and -1; gz_comp_stmtE)

         road (B) (g-residue 15:00Z item 3, TL 15:03Z item 1): the refusal a failed write leaves is carried to
    gzclose_w's retry by keep variants, not by a frame law. CALLS CHECKED between the refused write and the retry,
    plain: in this file, gz_comp's error tail after the refused write (at 0x17254, [ERR]) makes exactly three calls,
    __errno_location ([GzWriteApiE.errno_spec_r]), strerror ([strerror_spec_r]) and gz_error ([gz_error_stmt_r];
    inside it free, strlen, malloc and snprintf, which writes through a string FILE, no fd), then returns -1
    through the epilogue with no call; all three write
    sites (the direct loop's and the deflate loop's two) enter that tail. From there: gz_write's failure arm (GzP.GzWriteE) makes no call;
    gzputs / gzfwrite / gzputc return; the harness passes the same state to its next step (GzH's VLA_CLOSE) and the
    loop exits to the epilogue, whose first call is gzclose, which dispatches to gzclose_w with no call; gzclose_w
    skips gz_seek_pending (a stale handle has seek 0) and its gz_comp(Z_FINISH)'s first act on a stale handle is the
    retry ([gz_comp_okEs]). The retry's own error tail ([ERRS]) needs no carry and uses the base contracts. *)
(**

    gz_init when no buffer is allocated yet; a direct write's input written out in chunks; otherwise a
    pending deflateReset, then the [do { ... } while (have)] loop: [out] written out when full (or when
    flushing), deflate into the rest.  Writes cannot fail under forced-only ([GzCallees.write_ok_spec]),
    so gz_comp's errno arms are never entered; nor is its Z_STREAM_ERROR arm: deflate is called on a live
    stream ([zrd]'s flag) or with Z_FINISH.  The callees by
    their statements, the caller's world by [GzEnvLaws.env_laws]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzCallees
     GzDeflCalls GzEnvLaws GzCalleesE GzContractsE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzStale.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall GzInit GzInitE GzHead14 GzErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCallsG.
Import ListNotations.
(*           lia first without the context's disjunctions (each one doubles lia's work), then the full lia *)
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
Open Scope Z_scope.
Local Ltac br_trap := let K := fresh "K" in if_cases K; GiKit.br_norm K; [utrap_close K | clear K].
Local Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.
Lemma rw_cells_c8_cb8 : forall segs m A pre (w : word) post,
  rw_cells segs m A (pre ++ C8 w :: post) -> rw_cells segs m A (pre ++ CB 8 (le8 w) :: post).
Proof.
  intros segs m A pre w post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]].
  split; [split|].
  - apply cells_wf_app. split; [exact H1| split; [reflexivity| exact H3]].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.

(** 1.4: gz_comp stores errno = 0 before each write (GzP/GzErrno14's two laws, at [usegs]). *)

Section Comp.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hinit : gz_init_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
(**      write by lps's answers ([write_spec_e]); a failed write's errno through __errno_location and strerror
    (GzR.GzReadCallsG's plain callees, the same entries 0x22040 / 0x2204c). *)
Variable errno_at : St -> mem -> Z -> Prop.
Variables (errno_stack strerror_stack : Z).
(**       lps refuses an n-byte write on fd ([GzCalleesE.wr_refused]). Road (B) (TL 15:03Z): no frame law keeps a
    refusal; the error tail's callees keep it by their keep variants (GzR.GzWriteApiE, [gz_error_stmt_r] here,
    [errno_spec_r] / [strerror_spec_r] below). *)
Variable wr_refused : St -> Z -> Z -> Prop.
Hypothesis Hwrite : write_spec_e usegs gops gzio_callee_pc_u cstack_of addr env frame wr_ok wr_refused errno_at.
Hypothesis Hdefl : deflate_spec usegs gops gzio_callee_pc_u cstack_of addr zrd d_tin d_tout dblocks env frame.
Hypothesis Hdreset : dreset_spec usegs gops gzio_callee_pc_u cstack_of addr zrd d_tin d_tout dblocks env frame.
Hypothesis Hgzerr_r : GzWriteApiE.gz_error_stmt_r usegs gops gzio_pc_u stack_of addr env frame wr_refused.
Let Hgzerr : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame :=
  GzWriteApiE.gz_error_stmt_r_base usegs gops gzio_pc_u stack_of addr env frame wr_refused Hgzerr_r.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
Hypothesis Hstk_init : 80 + stack_of FGz_init <= stack_of FGz_comp.
Hypothesis Hstk_write : 80 + cstack_of CWrite <= stack_of FGz_comp.
Hypothesis Hstk_defl : 80 + cstack_of CDeflate <= stack_of FGz_comp.
Hypothesis Hstk_dreset : 80 + cstack_of CDeflateReset <= stack_of FGz_comp.
Hypothesis Hstk_err : 80 + stack_of FGz_error <= stack_of FGz_comp.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzrd_keep : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law usegs addr zri iblocks.
Hypothesis Hheap : law_heap_below addr env.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis law_errno_cell : errno_cell_lawU addr env.
Hypothesis law_errno : errno_write_lawU addr env frame.
Hypothesis law_errno_ptr : errno_ptr_lawU env.
Hypothesis Hzrd_weak : zrd_weak_law zrd.
Section Gen.
Variable fl : bool -> bool.
Local Notation zf := (fun r : bool => zrd (fl r)).
Lemma gz_rel_keep : forall m m' g,
  gz_rel usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m (addr (g_self g)) g ->
  0 <= s_ain (g_strm g) ->
  keeps usegs (gz_fp addr dblocks iblocks g) m m' ->
  (forall bs off ua, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 -> 0 < ua -> ua + off < 2 ^ 63 ->
     rw_cells usegs m (addr (g_self g) + GZ_OFF_STRM) [C8 (Z_to_bv 64 (ua + off))] -> agree_on m m' ua (zlen bs)) ->
  gz_rel usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g.
Proof using Hzri_keep Hzrd_keep.
  intros m m' g Hrel Hain0 Hk Hu.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  assert (Hblk : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (gz_fp addr dblocks iblocks g))
    by (left; reflexivity).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split.
  { apply (rw_cells_agree usegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| exact Hblk| lia|].
    rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  split.
  { apply (rw_cells_agree usegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| exact Hblk| unfold GZ_OFF_STRM; lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split; [exact Hf|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. destruct (Hfi Hs) as (p & Ep & ->). specialize (Hin Hs).
      apply (u8arr_agree usegs m m' _ _ Hin).
      assert (Hi : In (addr p, addr p + zlen (b_data (g_in g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
      apply (keeps_agree_iv usegs _ m m' _ _ _ _ Hk Hi); [lia|]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Hol. destruct (Hfo Hol) as (p & Ep & ->). specialize (Hout Hol).
      apply (u8arr_agree usegs m m' _ _ Hout).
      assert (Hi : In (addr p, addr p + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen (b_data (g_out g)))); apply in_owned_out;
            [destruct Hol as [Hs _]; exact Hs| exact Ep]).
      apply (keeps_agree_iv usegs _ m m' _ _ _ _ Hk Hi); [lia|]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Ha. specialize (Huser Ha). destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact Huser|].
      destruct Huser as (ua & Eni & Hu8 & Hsep & Hua & Hub & Hoff & Hob). exists ua. split; [exact Eni|].
      split; [| split; [exact Hsep| tauto]].
      apply (bytes_at_agree usegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
      change (Z.of_nat (length bs)) with (zlen bs).
      apply (Hu bs off ua eq_refl Ha Hua ltac:(lia)).
      unfold zs_head in Hzs. rewrite <- Eni.
      exact (rw_cells_prefix usegs _ _ [C8 (Z_to_bv 64 ni)] _ Hzs).
    - apply (u8arr_agree usegs m m' _ _ Hpath).
      assert (Hi : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                      (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
      apply (keeps_agree_iv usegs _ m m' _ _ _ _ Hk Hi); [lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
    - intros p bs Em. apply (u8arr_agree usegs m m' _ _ (Hmsg p bs Em)).
      assert (Hi : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen bs + 1)); apply (in_owned_msg _ _ _ _ _ Em)).
      apply (keeps_agree_iv usegs _ m m' _ _ _ _ Hk Hi); [lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate in Hz |- *. destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. apply (rw_cells_agree usegs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact Hk| exact Hblk| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzrd_keep _ m m' _ d Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split; [exact Hblk|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. unfold fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply (in_fp addr _ pn). apply in_owned_z. unfold z_allocs. rewrite Ez. exact Hpn.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri_keep m m' _ i Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split; [exact Hblk|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. unfold fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply (in_fp addr _ pn). apply in_owned_z. unfold z_allocs. rewrite Ez. exact Hpn. }
  split; assumption.
Qed.

(**       [gz_rel_keep] for a stale handle at [gz_rel_e]: its caller's buffer is forgotten, so only the footprint
    needs keeping. *)
Lemma gz_rel_keep_s : forall m m' g,
  gz_rel_e usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m (addr (g_self g)) g ->
  in_short g = true ->
  keeps usegs (gz_fp addr dblocks iblocks g) m m' ->
  gz_rel_e usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g.
Proof.
  intros m m' g Hrel Hsh Hk.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  assert (Hblk : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (gz_fp addr dblocks iblocks g))
    by (left; reflexivity).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split.
  { apply (rw_cells_agree usegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| exact Hblk| lia|].
    rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  split.
  { apply (rw_cells_agree usegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| exact Hblk| unfold GZ_OFF_STRM; lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split; [exact Hf|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. destruct (Hfi Hs) as (p & Ep & ->). specialize (Hin Hs).
      apply (u8arr_agree usegs m m' _ _ Hin).
      assert (Hi : In (addr p, addr p + zlen (b_data (g_in g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
      apply (keeps_agree_iv usegs _ m m' _ _ _ _ Hk Hi); [lia|]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Hol. destruct (Hfo Hol) as (p & Ep & ->). specialize (Hout Hol).
      apply (u8arr_agree usegs m m' _ _ Hout).
      assert (Hi : In (addr p, addr p + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen (b_data (g_out g)))); apply in_owned_out;
            [destruct Hol as [Hs _]; exact Hs| exact Ep]).
      apply (keeps_agree_iv usegs _ m m' _ _ _ _ Hk Hi); [lia|]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros _ Hl. rewrite Hsh in Hl. discriminate Hl.
    - apply (u8arr_agree usegs m m' _ _ Hpath).
      assert (Hi : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                      (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
      apply (keeps_agree_iv usegs _ m m' _ _ _ _ Hk Hi); [lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
    - intros p bs Em. apply (u8arr_agree usegs m m' _ _ (Hmsg p bs Em)).
      assert (Hi : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen bs + 1)); apply (in_owned_msg _ _ _ _ _ Em)).
      apply (keeps_agree_iv usegs _ m m' _ _ _ _ Hk Hi); [lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate in Hz |- *. destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. apply (rw_cells_agree usegs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact Hk| exact Hblk| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzrd_keep _ m m' _ d Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split; [exact Hblk|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. unfold fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply (in_fp addr _ pn). apply in_owned_z. unfold z_allocs. rewrite Ez. exact Hpn.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri_keep m m' _ i Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split; [exact Hblk|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. unfold fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply (in_fp addr _ pn). apply in_owned_z. unfold z_allocs. rewrite Ez. exact Hpn. }
  split; assumption.
Qed.

(** The caller's pending input: its [next_in] cell read the same, it is still above [sp]. *)
Lemma user_src_agree : forall m m' sp file (g : G),
  user_src usegs m sp file g -> agree_on m m' (file + GZ_OFF_STRM) 8 -> user_src usegs m' sp file g.
Proof using.
  intros m m' sp file g H Hag bs off ua E1 E2 E3 E4 Hb. apply (H bs off ua E1 E2 E3 E4).
  eapply bytes_at_agree; [exact Hb|]. intros x Hx. symmetry. apply Hag. rewrite length_le8 in Hx. lia.
Qed.
Lemma user_keep_premise : forall m m' sp file (g : G),
  user_src usegs m sp file g -> (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m x) ->
  forall bs off ua, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 -> 0 < ua -> ua + off < 2 ^ 63 ->
     rw_cells usegs m (file + GZ_OFF_STRM) [C8 (Z_to_bv 64 (ua + off))] -> agree_on m m' ua (zlen bs).
Proof using.
  intros m m' sp file g H Hab bs off ua E1 E2 E3 E4 Hc.
  pose proof (rw_cells_bytes_at usegs _ _ _ Hc) as Hb. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb.
  pose proof (H bs off ua E1 E2 E3 E4 Hb) as Hsp.
  intros x Hx. apply Hab. lia.
Qed.
Lemma le8_bytes_unique : forall m A v w, bytes_at usegs m A (le8 v) -> bytes_at usegs m A (le8 w) -> v = w.
Proof using.
  intros m A v w (_ & _ & Hv) (_ & _ & Hw).
  assert (E : le8 v = le8 w).
  { apply nth_error_ext. intros i. destruct (Nat.lt_ge_cases i 8) as [Hi|Hi].
    - rewrite <- (Hv i), <- (Hw i) by (rewrite length_le8; lia). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 v) i)), (proj2 (nth_error_None (le8 w) i)) by (rewrite length_le8; lia).
      reflexivity. }
  rewrite <- (le_bytes_to_word_le8 v), <- (le_bytes_to_word_le8 w), E. reflexivity.
Qed.
Lemma bytes_at_lsub : forall m A l off n, bytes_at usegs m A (gz_bytes l) -> 0 <= off -> 0 <= n -> off + n <= zlen l ->
  bytes_at usegs m (A + off) (gz_bytes (lsub l off n)).
Proof using.
  intros m A l off n Hb Ho Hn Hl. unfold lsub, zlen, gz_bytes in *.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in Hb. rewrite map_app in Hb. apply bytes_at_app in Hb.
  destruct Hb as [_ Hb]. rewrite length_map, length_firstn in Hb.
  replace (Z.of_nat (Init.Nat.min (Z.to_nat off) (length l))) with off in Hb by lia.
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat off) l)) in Hb. rewrite map_app in Hb.
  apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.
Lemma bytes_at_firstn : forall m A (l : list Z) k, bytes_at usegs m A (gz_bytes l) -> bytes_at usegs m A (gz_bytes (firstn k l)).
Proof using.
  intros m A l k Hb. unfold gz_bytes in *. rewrite <- (firstn_skipn k l) in Hb. rewrite map_app in Hb.
  apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.
Lemma avail_bytes : forall m g inp outp ni nxt start skip no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni -> g_size g <> 0 -> s_ain (g_strm g) <> 0 ->
  0 <= s_ain (g_strm g) -> bytes_at usegs m ni (gz_bytes (in_avail g)).
Proof using.
  intros m g inp outp ni nxt start skip no how eof past rst ao Hf Hmem Hs Ha Ha0.
  destruct Hmem as (Hin & _ & Huser & _ & _). destruct Hf as (Hfi & _ & _ & _ & _ & _ & Hfn & _).
  specialize (Huser Ha). specialize (Hfn Ha). unfold in_avail.
  destruct (s_src (g_strm g)) as [off|bs off].
  - destruct (Hfi Hs) as (p & Ep & Einp). subst ni. destruct Huser as [Ho Hob].
    apply bytes_at_lsub; [exact (proj1 (Hin Hs))| lia| lia| lia].
  - destruct Huser as (ua & -> & Hb & _ & _ & _ & Ho & Hob).
    apply bytes_at_lsub; [exact Hb| lia| lia| lia].
Qed.
Lemma fp_self_sep : forall (g : G) iv, ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  In iv (fp_of addr (gz_owned dblocks iblocks g)) ->
  addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g).
Proof using.
  intros g iv Hd Hin. unfold gz_fp, gz_allocs in Hd. cbn [fp_of map ivs_disjoint fst snd] in Hd.
  destruct Hd as [Hd _]. rewrite Forall_forall in Hd. exact (Hd iv Hin).
Qed.
Lemma swrap32_small : forall v, 0 <= v < 2 ^ 31 -> bv_swrap 32 (v mod 18446744073709551616 + 0) = v.
Proof using.
  intros v Hv. rewrite Z.add_0_r, (Z.mod_small v) by lia. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.
Lemma swrap32_small' : forall v, 0 <= v < 2 ^ 31 -> bv_swrap 32 (v + 0) = v.
Proof.
  intros v Hv. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.
Lemma land_31 : forall v, 0 <= v < 2 ^ 31 -> Z.land v 2147483647 = v.
Proof. intros v Hv. change 2147483647 with (Z.ones 31). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma land_32 : forall v, 0 <= v < 2 ^ 32 -> Z.land v 4294967295 = v.
Proof. intros v Hv. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma land_sign31 : forall v, 0 <= v < 2 ^ 31 -> Z.land v 2147483648 = 0.
Proof using.
  intros v Hv. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec i 31) as [->|Hne].
  - rewrite (Z.bits_above_log2 v 31); [reflexivity| lia|].
    destruct (Z.eq_dec v 0) as [E|E]; [rewrite E; cbn; lia|]. assert (Z.log2 v < 31) by (apply Z.log2_lt_pow2; lia). lia.
  - change 2147483648 with (2 ^ 31). rewrite Z.pow2_bits_false by lia. apply andb_false_r.
Qed.
Lemma swrap32_id : forall v, 0 <= v < 2 ^ 31 -> bv_swrap 32 v = v.
Proof using.
  intros v Hv. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.
Lemma signed64_small : forall v, - 2 ^ 63 <= v < 2 ^ 63 -> bv_signed (Z_to_bv 64 v) = v.
Proof using.
  intros v Hv. rewrite Z_to_bv_signed. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 64) with (2 ^ 63). change (bv_modulus 64) with (2 ^ 64).
  rewrite Z.mod_small by lia. lia.
Qed.
Lemma gz_ok_advance : forall (g : G) k, gz_ok g -> 0 <= k <= s_ain (g_strm g) -> gz_ok (in_advance k g).
Proof using.
  intros g k Hok Hk. unfold gz_ok, out_live in *.
  cbn [in_advance set_ain set_src set_strm g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_again g_start
       g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm s_ain s_nout s_aout].
  destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                   H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  unfold in_int in *. repeat split; try assumption; try lia.
Qed.
Lemma owned_advance : forall (g : G) k, owned dblocks iblocks (Some (in_advance k g)) = owned dblocks iblocks (Some g).
Proof using.
  intros g k. cbn [owned]. unfold in_advance, gz_allocs, gz_owned, z_allocs.
  cbn [set_ain set_src set_strm g_self g_size g_in g_out g_path g_msg g_strm s_z]. reflexivity.
Qed.
Lemma owned_xnext : forall (g : G) k, owned dblocks iblocks (Some (set_xnext k g)) = owned dblocks iblocks (Some g).
Proof using.
  intros g k. cbn [owned]. unfold set_xnext, gz_allocs, gz_owned, z_allocs.
  cbn [set_x g_self g_size g_in g_out g_path g_msg g_strm s_z]. reflexivity.
Qed.
Lemma gz_ok_xnext : forall (g : G) k, gz_ok g -> 0 <= k <= 2 * g_size g -> gz_ok (set_xnext k g).
Proof using.
  intros g k Hok Hk. unfold gz_ok, out_live in *.
  cbn [set_xnext set_x g_x x_have x_next x_pos g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_again g_start
       g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm].
  destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                   H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  unfold in_int in *. repeat split; try assumption; try lia.
Qed.
Lemma user_src_advance : forall m m' sp file (g : G) inp outp ni k,
  user_src usegs m sp file g -> gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  bytes_at usegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni)) ->
  bytes_at usegs m' (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 (ni + k))) ->
  0 <= k <= s_ain (g_strm g) ->
  user_src usegs m' sp file (in_advance k g).
Proof using.
  intros m m' sp file g inp outp ni k H Hmem Hb Hb' Hk bs off ua Esrc Ha Hua Hub Hcell.
  unfold in_advance in Esrc, Ha. cbn [set_ain set_src set_strm g_strm s_src s_ain] in Esrc, Ha.
  destruct Hmem as (_ & _ & Huser & _ & _).
  assert (Ha0 : s_ain (g_strm g) <> 0) by lia.
  specialize (Huser Ha0).
  destruct (s_src (g_strm g)) as [o|bs0 o] eqn:Eo; [discriminate|]. inversion Esrc; subst bs0 off.
  destruct Huser as (ua0 & Eni & _ & _ & Hua0 & Hub0 & Ho & Hob).
  pose proof (le8_bytes_unique m' _ _ _ Hb' Hcell) as E.
  apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit_wrap in E.
  rewrite !Z.mod_small in E by (unfold zlen in *; lia).
  assert (ua = ua0) by lia. subst ua.
  apply (H bs o ua0 Eo Ha0 Hua0 ltac:(unfold zlen in *; lia)). rewrite <- Eni. exact Hb.
Qed.
Lemma in_avail_len : forall m g inp outp ni, gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  s_ain (g_strm g) <> 0 -> 0 <= s_ain (g_strm g) -> zlen (in_avail g) = s_ain (g_strm g).
Proof using.
  intros m g inp outp ni Hmem Ha Ha0. destruct Hmem as (_ & _ & Huser & _ & _). specialize (Huser Ha).
  unfold in_avail, lsub, zlen. destruct (s_src (g_strm g)) as [off|bs off].
  - destruct Huser as [Ho Hob]. unfold zlen in Hob. rewrite length_firstn, length_skipn. lia.
  - destruct Huser as (ua & _ & _ & _ & _ & _ & Ho & Hob). unfold zlen in Hob. rewrite length_firstn, length_skipn. lia.
Qed.
Lemma rel_in_advance : forall m m' g k nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  rw_cells usegs m' A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
               (g_size g) (g_want g) inp outp (g_direct g) how start eof past
               (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(A + 136, A + 148)] m m' -> wmono usegs m m' ->
  rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head (ni + k) (s_ain (g_strm g) - k) ti no ao to p1 p2) ->
  0 <= k <= s_ain (g_strm g) ->
  gz_rel usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (in_advance k g).
Proof using Hzri_keep Hzrd_keep.
  intros m m' g k nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hhead Hf Hmem Hz Hdisj Hrng Hmu Hwm Hzs' Hk.
  assert (Efp : gz_fp addr dblocks iblocks (in_advance k g) = gz_fp addr dblocks iblocks g).
  { unfold in_advance, gz_fp, gz_allocs, gz_owned, z_allocs.
    cbn [set_ain set_src set_strm g_self g_size g_in g_out g_path g_msg g_strm s_z s_src s_ain s_nout s_aout].
    reflexivity. }
  assert (Hout : forall a n, (A + GZ_STATE_SIZE <= a \/ a + n <= A + 136 \/ A + 148 <= a) -> 0 <= n ->
                 disjoint_from [(A + 136, A + 148)] a n).
  { intros a n H Hn. cbn. unfold GZ_STATE_SIZE in H. split; [lia| exact I]. }
  pose proof (Forall_inv Hrng) as Hr0. cbn [fst snd] in Hr0.
  exists nxt, inp, outp, start, skip, (ni + k), no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  cbn [in_advance set_ain set_src set_strm g_self g_x g_mode g_fd g_path g_size g_want g_direct g_level g_strategy
       g_seek g_err g_msg s_ain].
  unfold msg_addr in *. cbn [set_ain set_src set_strm g_msg].
  split.
  { exact Hhead. }
  split; [exact Hzs'|].
  split.
  { destruct Hf as (Hfi & Hfo & Hfx & Hfr & Hfs & Hfk & Hfn & Hfc & Hf9).
    pose proof Hmem as (_ & _ & Huser9 & _).
    unfold gz_fields, out_live, comp_live.
    cbn [in_advance set_ain set_src set_strm g_size g_in g_out g_mode g_direct g_x g_strm g_start g_how g_eof g_past
         g_reset g_seek g_skip s_ain s_src s_nout s_aout].
    split; [exact Hfi|]. split; [exact Hfo|]. split; [exact Hfx|]. split; [exact Hfr|]. split; [exact Hfs|].
    split; [exact Hfk|]. split; [| split; [exact Hfc|]].
    { intros Ha'. assert (Ha : s_ain (g_strm g) <> 0) by lia. specialize (Hfn Ha).
      destruct (s_src (g_strm g)) as [off|bs off]; [lia| exact I]. }
    intros Hw. destruct (Hf9 Hw) as [Hf9a Hf9b]. split.
    - intros Hs. specialize (Hf9a Hs).
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [| exact I].
      destruct Hf9a as [[E1 E2] | (E1 & E2 & E3)].
      + left. split; [lia|].
        destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [Z0|Z0]; [lia|].
        specialize (Huser9 Z0). try rewrite Esrc in Huser9. lia.
      + right. lia.
    - intros Hs. destruct (Hf9b Hs) as [E1 E2]. rewrite E1. cbn. split; [f_equal; lia| lia]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    unfold gz_mem, out_live.
    cbn [in_advance set_ain set_src set_strm g_size g_in g_out g_mode g_direct g_strm g_path g_msg s_ain s_src].
    rewrite Efp.
    split.
    { intros Hs. pose proof (Hin Hs) as Hi. destruct Hf as (Hfi & _).
      destruct (Hfi Hs) as (p & Ep & ->). apply (u8arr_transport usegs _ _ _ _ _ Hi Hmu Hwm).
      assert (Hp : In (addr p, addr p + zlen (b_data (g_in g))) (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
      apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
      cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
    split.
    { intros Hol. pose proof (Hou Hol) as Ho. destruct Hf as (_ & Hfo & _).
      destruct (Hfo Hol) as (p & Ep & ->). apply (u8arr_transport usegs _ _ _ _ _ Ho Hmu Hwm).
      assert (Hp : In (addr p, addr p + zlen (b_data (g_out g))) (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ (p, zlen (b_data (g_out g)))); apply in_owned_out;
            [destruct Hol as [Hs _]; exact Hs| exact Ep]).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
      apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
      cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
    split.
    { intros Ha'. assert (Ha : s_ain (g_strm g) <> 0) by lia. specialize (Huser Ha).
      destruct (s_src (g_strm g)) as [off|bs off].
      - destruct Huser as [Ho Hob]. split; lia.
      - destruct Huser as (ua & Eni & Hb & Hsep & Hua & Hub & Ho & Hob).
        exists ua. split; [lia|]. split; [| split; [exact Hsep| lia]].
        pose proof (Forall_inv Hsep) as Hs0. cbn [fst snd] in Hs0. fold A in Hs0.
        eapply bytes_at_transport; [exact Hb| exact Hmu|]. apply Hout; [| unfold gz_bytes; lia].
        unfold gz_bytes, zlen in *. rewrite length_map. unfold GZ_STATE_SIZE in Hs0. lia. }
    split.
    { apply (u8arr_transport usegs _ _ _ _ _ Hpath Hmu Hwm).
      assert (Hp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                      (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
      fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
      cbn [length]. lia. }
    intros p bs Em. apply (u8arr_transport usegs _ _ _ _ _ (Hmsg p bs Em) Hmu Hwm).
    assert (Hp : In (addr p, addr p + (zlen bs + 1)) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (p, zlen bs + 1)); apply (in_owned_msg _ _ _ _ _ Em)).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
    cbn [length]. lia. }
  split.
  { unfold gz_zstate in Hz |- *. cbn [in_advance set_ain set_src set_strm g_strm s_z].
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
      cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzrd_keep _ m m' _ d Hzr). apply (munch_keeps usegs _ _ m m' Hmu Hwm).
      intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). cbn. split; [| exact I].
      destruct Hin as [E|Hin]; [inversion E; subst; unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *; lia|].
      unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as (pn & E & Hpn).
      assert (Hp : In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ pn); apply in_owned_z; unfold z_allocs; rewrite Ez; exact Hpn).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
      fold A in Hd. inversion E; subst. unfold GZ_STATE_SIZE in Hd. lia.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri_keep m m' _ i Hzr). apply (munch_keeps usegs _ _ m m' Hmu Hwm).
      intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). cbn. split; [| exact I].
      destruct Hin as [E|Hin]; [inversion E; subst; unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *; lia|].
      unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as (pn & E & Hpn).
      assert (Hp : In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ pn); apply in_owned_z; unfold z_allocs; rewrite Ez; exact Hpn).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
      fold A in Hd. inversion E; subst. unfold GZ_STATE_SIZE in Hd. lia. }
  rewrite Efp. split; assumption.
Qed.
Lemma gz_mem_munch : forall lo hi m m' g inp outp nxt start skip ni no how eof past rst ao,
  let A := addr (g_self g) in
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono usegs m m' -> A <= lo -> hi <= A + GZ_STATE_SIZE ->
  gz_mem usegs addr dblocks iblocks m' g inp outp ni.
Proof using.
  intros lo hi m m' g inp outp nxt start skip ni no how eof past rst ao A Hf Hmem Hdisj Hmu Hwm Hlo Hhi.
  assert (Hout : forall a n, (A + GZ_STATE_SIZE <= a \/ a + n <= A) -> 0 <= n -> disjoint_from [(lo, hi)] a n).
  { intros a n H Hn. cbn. split; [lia| exact I]. }
  destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
  split.
  { intros Hs. pose proof (Hin Hs) as Hi. destruct Hf as (Hfi & _).
    destruct (Hfi Hs) as (p & Ep & ->). apply (u8arr_transport usegs _ _ _ _ _ Hi Hmu Hwm).
    assert (Hp : In (addr p, addr p + zlen (b_data (g_in g))) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
    apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
    cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
  split.
  { intros Hol. pose proof (Hou Hol) as Ho. destruct Hf as (_ & Hfo & _).
    destruct (Hfo Hol) as (p & Ep & ->). apply (u8arr_transport usegs _ _ _ _ _ Ho Hmu Hwm).
    assert (Hp : In (addr p, addr p + zlen (b_data (g_out g))) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (p, zlen (b_data (g_out g)))); apply in_owned_out;
          [destruct Hol as [Hs _]; exact Hs| exact Ep]).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
    apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
    cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
  split.
  { intros Ha. specialize (Huser Ha). destruct (s_src (g_strm g)) as [off|bs off]; [exact Huser|].
    destruct Huser as (ua & Eni & Hb & Hsep & Hua & Hub & Ho & Hob).
    exists ua. split; [exact Eni|]. split; [| split; [exact Hsep| tauto]].
    pose proof (Forall_inv Hsep) as Hs0. cbn [fst snd] in Hs0. fold A in Hs0.
    eapply bytes_at_transport; [exact Hb| exact Hmu|]. apply Hout; [| unfold gz_bytes; lia].
    unfold gz_bytes, zlen in *. rewrite length_map. lia. }
  split.
  { apply (u8arr_transport usegs _ _ _ _ _ Hpath Hmu Hwm).
    assert (Hp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                    (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
    cbn [length]. lia. }
  intros p bs Em. apply (u8arr_transport usegs _ _ _ _ _ (Hmsg p bs Em) Hmu Hwm).
  assert (Hp : In (addr p, addr p + (zlen bs + 1)) (fp_of addr (gz_owned dblocks iblocks g)))
    by (apply (in_fp addr _ (p, zlen bs + 1)); apply (in_owned_msg _ _ _ _ _ Em)).
  pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
  fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
  cbn [length]. lia.
Qed.
Lemma gz_zstate_munch : forall lo hi m m' (g : G) ti to,
  let A := addr (g_self g) in
  gz_zstate usegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono usegs m m' -> A <= lo -> hi <= A + 184 ->
  gz_zstate usegs zf zri d_tin d_tout i_tin i_tout m' (A + GZ_OFF_STRM) g ti to.
Proof using Hzri_keep Hzrd_keep.
  intros lo hi m m' g ti to A Hz Hdisj Hmu Hwm Hlo Hhi.
  unfold gz_zstate in Hz |- *. destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
  - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
    cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
  - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
    apply (Hzrd_keep _ m m' _ d Hzr). apply (munch_keeps usegs _ _ m m' Hmu Hwm).
    intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). cbn. split; [| exact I].
    destruct Hin as [E|Hin]; [inversion E; subst; unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *; lia|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as (pn & E & Hpn).
    assert (Hp : In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ pn); apply in_owned_z; unfold z_allocs; rewrite Ez; exact Hpn).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. inversion E; subst. unfold GZ_STATE_SIZE in Hd. lia.
  - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
    apply (Hzri_keep m m' _ i Hzr). apply (munch_keeps usegs _ _ m m' Hmu Hwm).
    intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). cbn. split; [| exact I].
    destruct Hin as [E|Hin]; [inversion E; subst; unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *; lia|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as (pn & E & Hpn).
    assert (Hp : In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ pn); apply in_owned_z; unfold z_allocs; rewrite Ez; exact Hpn).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. inversion E; subst. unfold GZ_STATE_SIZE in Hd. lia.
Qed.
Lemma rel_hz : forall lo hi m m' g g' nxt inp outp start skip ni no ti to how eof past rst ao
                      nxt' start' skip' no' how' eof' past' rst' ao' pad0 pad1 p1' p2',
  let A := addr (g_self g) in
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g' ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono usegs m m' -> A <= lo -> hi <= A + 184 ->
  rw_cells usegs m' A (head_cells addr g' nxt' inp outp start' skip' how' eof' past' rst' pad0 pad1) ->
  rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no' ao' to p1' p2') ->
  gz_fields addr g' inp outp nxt' start' skip' ni no' how' eof' past' rst' ao' ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g -> g_msg g' = g_msg g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  s_src (g_strm g') = s_src (g_strm g) -> s_ain (g_strm g') = s_ain (g_strm g) -> s_z (g_strm g') = s_z (g_strm g) ->
  gz_rel usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
Proof using Hzri_keep Hzrd_keep.
  intros lo hi m m' g g' nxt inp outp start skip ni no ti to how eof past rst ao nxt' start' skip' no' how' eof'
         past' rst' ao' pad0 pad1 p1' p2' A Hf Hmem Hz Hdisj Hrng Hmu Hwm Hlo Hhi Hhead' Hzs' Hf'
         Eself Ein Eout Epath Emsg Esize Emode Edirect Esrc Eain Ez.
  assert (Efp : gz_fp addr dblocks iblocks g' = gz_fp addr dblocks iblocks g).
  { unfold gz_fp, gz_allocs, gz_owned, z_allocs, buf_allocs. rewrite Eself, Ein, Eout, Epath, Emsg, Esize, Ez.
    reflexivity. }
  pose proof (gz_mem_munch lo hi m m' g inp outp nxt start skip ni no how eof past rst ao Hf Hmem Hdisj Hmu Hwm
                ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia)) as Hmem'.
  pose proof (gz_zstate_munch lo hi m m' g' ti to) as Hz'. cbv zeta in Hz'. rewrite Eself in Hz'.
  specialize (Hz' Hz ltac:(rewrite Efp; exact Hdisj) Hmu Hwm ltac:(lia) ltac:(lia)).
  exists nxt', inp, outp, start', skip', ni, no', ti, to, how', eof', past', rst', ao', pad0, pad1, p1', p2'.
  split; [exact Hhead'|]. split; [exact Hzs'|]. split; [exact Hf'|].
  split.
  { unfold gz_mem, out_live in *. rewrite Esize, Ein, Eout, Emode, Edirect, Eain, Esrc, Epath, Emsg, Efp. exact Hmem'. }
  split; [exact Hz'|].
  rewrite Efp. split; assumption.
Qed.

(** A pure step of the model ([gd_deflate], [gd_reset]) answered by a call whose act returns it. *)
(** 1.4 (            , item B): after [state->again = v] (gz_comp's store at A + 76: 0 before each write, 1 after a
    write refused with EAGAIN), the handle is [set_again v g]: the head's again cell holds v
    ([GzHead14.head_again_set], [pad0_ag_14]), and nothing else of the handle moved. *)
Lemma rel_again : forall v m m' g nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  (* the old head's pad0 lengths (GzHead14.head_cells_pad0_len / gz_head_pad0_len), taken before the store *)
  (16 <= length pad0)%nat -> (12 <= length (pad0_14 g pad0))%nat ->
  rw_cells usegs m' A
    [C4 (Z_to_bv 64 (x_have (g_x g))); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (Z_to_bv 64 nxt);
     C8 (Z_to_bv 64 (x_pos (g_x g))); C4 (Z_to_bv 64 (g_mode g)); C4 (Z_to_bv 64 (g_fd g));
     C8 (Z_to_bv 64 (addr (fst (g_path g)))); C4 (Z_to_bv 64 (g_size g)); C4 (Z_to_bv 64 (g_want g));
     C8 (Z_to_bv 64 inp); C8 (Z_to_bv 64 outp); C4 (Z_to_bv 64 (g_direct g));
     CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (Z_to_bv 64 how); C4 (Z_to_bv 64 v);
     C8 (Z_to_bv 64 start); C4 (Z_to_bv 64 eof); C4 (Z_to_bv 64 past); C4 (Z_to_bv 64 (g_level g));
     C4 (Z_to_bv 64 (g_strategy g)); C4 (Z_to_bv 64 rst); CB 4 pad1; C8 (Z_to_bv 64 skip); C4 (Z_to_bv 64 (g_err g));
     CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (Z_to_bv 64 (msg_addr addr g))] ->
  rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(A + 76, A + 80)] m m' -> wmono usegs m m' ->
  gz_rel usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (set_again v g).
Proof.
  intros v m m' g nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         L16 L12 Hhead' Hzs' Hf Hmem Hz Hdisj Hrng Hmu Hwm.
  pose proof (head_again_set usegs m' A (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g)
                (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start eof past (g_level g)
                (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1 v L12 Hhead') as Hh.
  rewrite (pad0_ag_14 g pad0 v L16) in Hh.
  apply (rel_hz (A + 76) (A + 80) m m' g (set_again v g) nxt inp outp start skip ni no ti to how eof past rst ao
           nxt start skip no how eof past rst ao pad0 pad1 p1 p2); try reflexivity.
  - exact Hf.
  - exact Hmem.
  - exact Hz.
  - exact Hdisj.
  - exact Hrng.
  - exact Hmu.
  - exact Hwm.
  - fold A. lia.
  - fold A. lia.
  - exact Hh.
  - exact Hzs'.
  - exact Hf.
Qed.

(** [gz_mem_munch] at [gz_mem_e] (a stale handle:     ). *)
Lemma gz_mem_e_munch : forall lo hi m m' g inp outp nxt start skip ni no how eof past rst ao,
  let A := addr (g_self g) in
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem_e usegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono usegs m m' -> A <= lo -> hi <= A + GZ_STATE_SIZE ->
  gz_mem_e usegs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros lo hi m m' g inp outp nxt start skip ni no how eof past rst ao A Hf Hmem Hdisj Hmu Hwm Hlo Hhi.
  assert (Hout : forall a n, (A + GZ_STATE_SIZE <= a \/ a + n <= A) -> 0 <= n -> disjoint_from [(lo, hi)] a n).
  { intros a n H Hn. cbn. split; [lia| exact I]. }
  destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
  split.
  { intros Hs. pose proof (Hin Hs) as Hi. destruct Hf as (Hfi & _).
    destruct (Hfi Hs) as (p & Ep & ->). apply (u8arr_transport usegs _ _ _ _ _ Hi Hmu Hwm).
    assert (Hp : In (addr p, addr p + zlen (b_data (g_in g))) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
    apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
    cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
  split.
  { intros Hol. pose proof (Hou Hol) as Ho. destruct Hf as (_ & Hfo & _).
    destruct (Hfo Hol) as (p & Ep & ->). apply (u8arr_transport usegs _ _ _ _ _ Ho Hmu Hwm).
    assert (Hp : In (addr p, addr p + zlen (b_data (g_out g))) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (p, zlen (b_data (g_out g)))); apply in_owned_out;
          [destruct Hol as [Hs _]; exact Hs| exact Ep]).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
    apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
    cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
  split.
  { intros Ha Hns. specialize (Huser Ha Hns). destruct (s_src (g_strm g)) as [off|bs off]; [exact Huser|].
    destruct Huser as (ua & Eni & Hb & Hsep & Hua & Hub & Ho & Hob).
    exists ua. split; [exact Eni|]. split; [| split; [exact Hsep| tauto]].
    pose proof (Forall_inv Hsep) as Hs0. cbn [fst snd] in Hs0. fold A in Hs0.
    eapply bytes_at_transport; [exact Hb| exact Hmu|]. apply Hout; [| unfold gz_bytes; lia].
    unfold gz_bytes, zlen in *. rewrite length_map. lia. }
  split.
  { apply (u8arr_transport usegs _ _ _ _ _ Hpath Hmu Hwm).
    assert (Hp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                    (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
    cbn [length]. lia. }
  intros p bs Em. apply (u8arr_transport usegs _ _ _ _ _ (Hmsg p bs Em) Hmu Hwm).
  assert (Hp : In (addr p, addr p + (zlen bs + 1)) (fp_of addr (gz_owned dblocks iblocks g)))
    by (apply (in_fp addr _ (p, zlen bs + 1)); apply (in_owned_msg _ _ _ _ _ Em)).
  pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
  fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
  cbn [length]. lia.
Qed.

(** [rel_again] at [gz_rel_e] (a stale handle, gzclose_w's retry at 1.4: again = 0 before the refused write, and
    again = 1 after it on EAGAIN). *)
Lemma rel_again_s : forall v m m' g nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  (16 <= length pad0)%nat -> (12 <= length (pad0_14 g pad0))%nat ->
  rw_cells usegs m' A
    [C4 (Z_to_bv 64 (x_have (g_x g))); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (Z_to_bv 64 nxt);
     C8 (Z_to_bv 64 (x_pos (g_x g))); C4 (Z_to_bv 64 (g_mode g)); C4 (Z_to_bv 64 (g_fd g));
     C8 (Z_to_bv 64 (addr (fst (g_path g)))); C4 (Z_to_bv 64 (g_size g)); C4 (Z_to_bv 64 (g_want g));
     C8 (Z_to_bv 64 inp); C8 (Z_to_bv 64 outp); C4 (Z_to_bv 64 (g_direct g));
     CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (Z_to_bv 64 how); C4 (Z_to_bv 64 v);
     C8 (Z_to_bv 64 start); C4 (Z_to_bv 64 eof); C4 (Z_to_bv 64 past); C4 (Z_to_bv 64 (g_level g));
     C4 (Z_to_bv 64 (g_strategy g)); C4 (Z_to_bv 64 rst); CB 4 pad1; C8 (Z_to_bv 64 skip); C4 (Z_to_bv 64 (g_err g));
     CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (Z_to_bv 64 (msg_addr addr g))] ->
  rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem_e usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(A + 76, A + 80)] m m' -> wmono usegs m m' ->
  gz_rel_e usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (set_again v g).
Proof.
  intros v m m' g nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         L16 L12 Hhead' Hzs' Hf Hmem Hz Hdisj Hrng Hmu Hwm.
  pose proof (head_again_set usegs m' A (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g)
                (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start eof past (g_level g)
                (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1 v L12 Hhead') as Hh.
  rewrite (pad0_ag_14 g pad0 v L16) in Hh.
  pose proof (gz_mem_e_munch (A + 76) (A + 80) m m' g inp outp nxt start skip ni no how eof past rst ao Hf Hmem Hdisj
                Hmu Hwm ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia)) as Hmem'.
  pose proof (gz_zstate_munch (A + 76) (A + 80) m m' g ti to) as Hz'. cbv zeta in Hz'.
  specialize (Hz' Hz Hdisj Hmu Hwm ltac:(lia) ltac:(lia)).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hh|]. split; [exact Hzs'|]. split; [exact Hf|]. split; [exact Hmem'|].
  split; [exact Hz'|]. split; assumption.
Qed.

Lemma implM_pure : forall {A B} (e : A) (k : A -> M St B) s Q ms,
  implM usegs (mbind (mret e) k) s Q ms -> implM usegs (k e) s Q ms.
Proof. intros A B e k s Q ms H. exact H. Qed.
Lemma implM_ret_bind : forall {A B} (a : A) (k : A -> M St B) s Q ms,
  implM usegs (k a) s Q ms -> implM usegs (mbind (mret a) k) s Q ms.
Proof. intros A B a k s Q ms H. exact H. Qed.
Lemma corrupt_bytes : forall m, mem_inv usegs m ->
  bytes_at usegs m (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x292)%Z) (gz_bytes (msg_deflate_corrupt ++ [0])).
Proof using.
  intros m Hmi. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma gzbytes_app : forall l1 l2, gz_bytes (l1 ++ l2) = gz_bytes l1 ++ gz_bytes l2.
Proof. intros l1 l2. unfold gz_bytes. apply map_app. Qed.
Lemma u8arr_app : forall m a l1 l2,
  u8arr usegs m a (l1 ++ l2) <-> u8arr usegs m a l1 /\ u8arr usegs m (a + Z.of_nat (length l1)) l2.
Proof using.
  intros m a l1 l2. unfold u8arr. rewrite bytes_at_app, length_app, Nat2Z.inj_add. split.
  - intros [[B1 B2] (Ha & Hl & W)]. split; split; try assumption.
    + split; [lia|]. split; [lia|]. intros i Hi. apply W. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (a + Z.of_nat (length l1) + i) with (a + (Z.of_nat (length l1) + i)) by lia. apply W. lia.
  - intros [[B1 (Ha & Hl & W1)] [B2 (Ha2 & Hl2 & W2)]]. split; [split; assumption|].
    split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_le_dec i (Z.of_nat (length l1))) as [Hlt|Hge].
    + apply W1. lia.
    + replace (a + i) with (a + Z.of_nat (length l1) + (i - Z.of_nat (length l1))) by lia. apply W2. lia.
Qed.
Lemma lput_len : forall l off bs, 0 <= off -> off + zlen bs <= zlen l -> zlen (lput l off bs) = zlen l.
Proof. intros l off bs H1 H2. unfold lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. lia. Qed.
Lemma lput_split : forall l off bs, 0 <= off -> off + zlen bs <= zlen l ->
  lput l off bs = firstn (Z.to_nat off) l ++ lput (skipn (Z.to_nat off) l) 0 bs.
Proof using.
  intros l off bs H1 H2. unfold lput. change (Z.to_nat 0) with 0%nat. cbn [firstn app Nat.add]. rewrite skipn_skipn.
  replace (length bs + Z.to_nat off)%nat with (Z.to_nat off + length bs)%nat by lia. reflexivity.
Qed.
Lemma lsub_tail : forall l off n, 0 <= off -> 0 <= n -> off + n = zlen l -> lsub l off n = skipn (Z.to_nat off) l.
Proof. intros l off n H1 H2 H3. unfold lsub, zlen in *. apply firstn_all2. rewrite length_skipn. lia. Qed.
Lemma in_avail_nil : forall (g : G), s_ain (g_strm g) = 0 -> in_avail g = [].
Proof. intros g E. unfold in_avail, lsub. rewrite E. destruct (s_src (g_strm g)); reflexivity. Qed.
Lemma in_avail_len0 : forall m (g : G) inp outp ni, gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  0 <= s_ain (g_strm g) -> zlen (in_avail g) = s_ain (g_strm g).
Proof using.
  intros m g inp outp ni Hmem Ha. destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E].
  - rewrite (in_avail_nil g E), E. reflexivity.
  - exact (in_avail_len m g inp outp ni Hmem E Ha).
Qed.
Lemma zs_head_mod : forall ni ai ti no ao to p1 p2,
  zs_head ni ai ti no ao to p1 p2 = zs_head (ni mod 2 ^ 64) ai ti no ao to p1 p2.
Proof. intros. unfold zs_head. rewrite Z_to_bv_mod64. reflexivity. Qed.
Lemma disjoint_from_forall : forall W a n, Forall (fun jv => a + n <= fst jv \/ snd jv <= a) W -> disjoint_from W a n.
Proof using.
  induction W as [|[lo hi] W IH]; intros a n H; cbn; [exact I|].
  apply Forall_cons_iff in H. destruct H as [H1 H2]. cbn [fst snd] in H1. split; [lia| apply IH; exact H2].
Qed.
Lemma gz_fp_live : forall (g : G) pi po d, g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  s_z (g_strm g) = ZDef d ->
  gz_fp addr dblocks iblocks g =
    (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: (addr pi, addr pi + zlen (b_data (g_in g)))
    :: (addr po, addr po + zlen (b_data (g_out g)))
    :: (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
    :: fp_of addr (msg_allocs g) ++ fp_of addr (dblocks d).
Proof using.
  intros g pi po d Hs Hpi Hpo Ez. unfold gz_fp, gz_allocs, gz_owned, buf_allocs, z_allocs, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs), Hpi, Hpo, Ez. unfold fp_of. cbn [app map fst snd].
  destruct (g_msg g) as [[q cs]|]; cbn [app map fst snd]; reflexivity.
Qed.
Definition zkeep (g : G) (inp outp k : Z) : list (Z * Z) :=
  [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM); (inp, inp + zlen (b_data (g_in g))); (outp, outp + k);
   (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))] ++ fp_of addr (msg_allocs g).
Lemma zkeep_disj : forall (g : G) pi po d k we,
  let A := addr (g_self g) in
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= k -> k <= we -> we <= zlen (b_data (g_out g)) ->
  disj_all ((A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_PUB) :: (addr po + k, addr po + we)
            :: (A + GZ_OFF_STRM + ZSTREAM_PUB, A + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (dblocks d))
           (zkeep g (addr pi) (addr po) k).
Proof using.
  intros g pi po d k we A Hs Hpi Hpo Ez Hdisj Hk1 Hk2 Hk3.
  rewrite (gz_fp_live g pi po d Hs Hpi Hpo Ez) in Hdisj.
  unfold zkeep, disj_all, msg_allocs in *. subst A.
  unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *.
  pose proof (Nat2Z.is_nonneg (length (b_data (g_in g)))) as Hil. pose proof (Nat2Z.is_nonneg (length (snd (g_path g)))) as Hpl.
  unfold zlen in *.
  destruct (g_msg g) as [[q cs]|]; unfold fp_of in *; cbn [map app fst snd ivs_disjoint] in *;
    repeat match goal with
           | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
           | H : _ /\ _ |- _ => destruct H
           end; cbn [fst snd] in *;
    repeat (apply Forall_cons; [cbn [fst snd disjoint_from]; repeat split; try lia;
              apply disjoint_from_forall;
              match goal with H : Forall _ (map _ (dblocks d)) |- _ =>
                eapply Forall_impl; [| exact H]; intros [x y] Hxy; cbn [fst snd] in *; lia end|]);
    apply Forall_nil.
Qed.
Lemma disj_all_drop2 : forall a b W K, disj_all (a :: b :: W) K -> disj_all (a :: W) K.
Proof using.
  intros [a1 a2] [b1 b2] W K H. unfold disj_all in *. eapply Forall_impl; [| exact H].
  intros [x y] Hxy. cbn [disjoint_from fst snd] in *. destruct Hxy as (H1 & H2 & H3). split; assumption.
Qed.
Lemma owned_in_drop2 : forall O a b W, owned_in addr O (a :: b :: W) -> owned_in addr O (a :: W).
Proof using.
  intros O a b W H. unfold owned_in in *. apply Forall_cons_iff in H. destruct H as [Ha H].
  apply Forall_cons_iff in H. destruct H as [_ H]. constructor; assumption.
Qed.
Lemma owned_in_live : forall (g : G) pi po d k we,
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  0 <= k -> k <= we -> we <= zlen (b_data (g_out g)) ->
  owned_in addr (owned dblocks iblocks (Some g))
    ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE) :: (addr po + k, addr po + we)
     :: fp_of addr (dblocks d)).
Proof using.
  intros g pi po d k we Hs Hpi Hpo Ez Hk1 Hk2 Hk3. unfold owned_in.
  assert (Efo : fp_of addr (owned dblocks iblocks (Some g)) = gz_fp addr dblocks iblocks g) by reflexivity.
  rewrite Efo, (gz_fp_live g pi po d Hs Hpi Hpo Ez).
  apply Forall_cons.
  { exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  apply Forall_cons.
  { exists (addr po), (addr po + zlen (b_data (g_out g))). split; [right; right; left; reflexivity|].
    cbn [fst snd]. lia. }
  apply Forall_forall. intros iv Hiv. exists (fst iv), (snd iv). split; [| lia].
  right. right. right. right. apply in_or_app. right. destruct iv as [a b]. exact Hiv.
Qed.
Lemma kx_off_owned : forall O sp Kx, owned_in addr O Kx -> kx_off addr O sp Kx.
Proof using.
  intros O sp Kx H. unfold kx_off, owned_in in *. eapply Forall_impl; [| exact H].
  intros iv Hiv. left. constructor; [exact Hiv| constructor].
Qed.
Lemma zkeep_owned : forall (g : G) pi po k,
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> 0 <= k <= zlen (b_data (g_out g)) ->
  owned_in addr (owned dblocks iblocks (Some g)) (zkeep g (addr pi) (addr po) k).
Proof using.
  intros g pi po k Hs Hpi Hpo Hk. unfold owned_in, zkeep.
  assert (Hself : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (owned dblocks iblocks (Some g))))
    by (left; reflexivity).
  assert (Hin : In (addr pi, addr pi + zlen (b_data (g_in g))) (fp_of addr (owned dblocks iblocks (Some g))))
    by (right; apply (in_fp addr _ (pi, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Hpi]).
  assert (Hout : In (addr po, addr po + zlen (b_data (g_out g))) (fp_of addr (owned dblocks iblocks (Some g))))
    by (right; apply (in_fp addr _ (po, zlen (b_data (g_out g)))); apply in_owned_out; [exact Hs| exact Hpo]).
  assert (Hpath : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                     (fp_of addr (owned dblocks iblocks (Some g))))
    by (right; apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
  pose proof (Nat2Z.is_nonneg (length (b_data (g_in g)))) as Hil. unfold zlen in *.
  apply Forall_cons.
  { exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE). split; [exact Hself|].
    cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia. }
  apply Forall_cons.
  { exists (addr pi), (addr pi + Z.of_nat (length (b_data (g_in g)))). split; [exact Hin| cbn [fst snd]; lia]. }
  apply Forall_cons.
  { exists (addr po), (addr po + Z.of_nat (length (b_data (g_out g)))). split; [exact Hout| cbn [fst snd]; lia]. }
  apply Forall_cons.
  { exists (addr (fst (g_path g))), (addr (fst (g_path g)) + (Z.of_nat (length (snd (g_path g))) + 1)).
    split; [exact Hpath| cbn [fst snd]; lia]. }
  unfold msg_allocs. destruct (g_msg g) as [[q cs]|] eqn:Em; cbn [fp_of map app fst snd]; [| apply Forall_nil].
  apply Forall_cons; [| apply Forall_nil]. exists (addr q), (addr q + (zlen cs + 1)).
  split; [| cbn [fst snd]; lia].
  right. apply (in_fp addr _ (q, zlen cs + 1)). apply (in_owned_msg _ _ _ _ _ Em).
Qed.
Lemma win_apart : forall (g : G) pi po d k n,
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= k -> 0 <= n -> k + n <= zlen (b_data (g_out g)) ->
  disjoint_from ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                 :: fp_of addr (dblocks d)) (addr po + k) n.
Proof using.
  intros g pi po d k n Hs Hpi Hpo Ez Hdisj Hk Hn Hkn.
  rewrite (gz_fp_live g pi po d Hs Hpi Hpo Ez) in Hdisj. cbn [ivs_disjoint] in Hdisj.
  destruct Hdisj as (Dself & _ & Dout & _).
  apply Forall_cons_iff in Dself. destruct Dself as [_ Dself]. apply Forall_cons_iff in Dself. destruct Dself as [Dso _].
  cbn [fst snd] in Dso.
  apply Forall_cons_iff in Dout. destruct Dout as [_ Dout]. apply Forall_app in Dout. destruct Dout as [_ Ddbl].
  cbn [disjoint_from]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *.
  split; [lia|]. apply disjoint_from_forall. eapply Forall_impl; [| exact Ddbl].
  intros [x y] Hxy. cbn [fst snd] in *. lia.
Qed.
Lemma in_place_live : forall m (g : G) pi po d inp outp nxt start skip ni no how eof past rst ao (sp sp' : word) file,
  comp_live g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= s_ain (g_strm g) ->
  user_src usegs m sp file g -> bytes_at usegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni)) ->
  bv_unsigned sp' <= bv_unsigned sp ->
  in_place addr dblocks (owned dblocks iblocks (Some g)) sp' (addr (g_self g) + GZ_OFF_STRM) ni d (in_avail g).
Proof using.
  intros m g pi po d inp outp nxt start skip ni no how eof past rst ao sp sp' file
         Hcl Hpi Hpo Ez Hf Hmem Hdisj Ha0 Hus Hcell Hsp.
  unfold in_place.
  destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [left; exact (in_avail_nil g E)|]. right.
  rewrite (in_avail_len m g inp outp ni Hmem E Ha0).
  pose proof Hcl as (Hsz & Hmw & Hd0).
  pose proof Hf as (Hfi & _ & _ & _ & _ & _ & Hfni & _). pose proof Hmem as (_ & _ & Huser & _ & _).
  specialize (Hfni E). specialize (Huser E).
  destruct (Hfi Hsz) as (p & Ep & Einp). rewrite Hpi in Ep. inversion Ep; subst p.
  revert Hfni Huser. destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; intros Hfni Huser.
  - left. destruct Huser as [Ho Hob].
    split.
    + apply Forall_cons; [| apply Forall_nil]. exists (addr pi), (addr pi + zlen (b_data (g_in g))).
      split; [right; apply (in_fp addr _ (pi, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hsz| exact Hpi]|].
      cbn [fst snd]. unfold zlen in *. lia.
    + pose proof Hdisj as Hd. rewrite (gz_fp_live g pi po d Hsz Hpi Hpo Ez) in Hd. cbn [ivs_disjoint] in Hd.
      destruct Hd as (Dself & Din & _).
      apply Forall_cons_iff in Dself. destruct Dself as [Dsi _]. cbn [fst snd] in Dsi.
      apply Forall_cons_iff in Din. destruct Din as [_ Din]. apply Forall_cons_iff in Din. destruct Din as [_ Din].
      apply Forall_app in Din. destruct Din as [_ Ddbl].
      cbn [disjoint_from]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *. unfold zlen in *.
      split; [lia|]. apply disjoint_from_forall. eapply Forall_impl; [| exact Ddbl].
      intros [x y] Hxy. cbn [fst snd] in *. lia.
  - right. destruct Huser as (ua & Eni & _ & _ & Hua & Hub & Ho & Hob).
    assert (Hspua : bv_unsigned sp <= ua).
    { apply (Hus bs off ua Esrc E Hua); [lia|]. rewrite <- Eni. exact Hcell. }
    unfold zlen in *. lia.
Qed.
Lemma write_place_in : forall m (g : G) inp outp nxt start skip ni no how eof past rst ao (sp sp' : word) file put,
  g_size g <> 0 -> gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni -> s_ain (g_strm g) <> 0 -> 0 <= put <= s_ain (g_strm g) ->
  user_src usegs m sp file g -> bytes_at usegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni)) ->
  bv_unsigned sp' <= bv_unsigned sp ->
  (exists p k, In (p, k) (owned dblocks iblocks (Some g)) /\ addr p <= ni /\ ni + put <= addr p + k)
  \/ bv_unsigned sp' <= ni.
Proof using.
  intros m g inp outp nxt start skip ni no how eof past rst ao sp sp' file put Hsz Hf Hmem E Hput Hus Hcell Hsp.
  pose proof Hf as (Hfi & _ & _ & _ & _ & _ & Hfni & _). pose proof Hmem as (_ & _ & Huser & _ & _).
  specialize (Hfni E). specialize (Huser E).
  destruct (Hfi Hsz) as (p & Ep & Einp).
  revert Hfni Huser. destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; intros Hfni Huser.
  - left. destruct Huser as [Ho Hob]. exists p, (zlen (b_data (g_in g))).
    split; [cbn [owned gz_allocs]; right; apply in_owned_in; [exact Hsz| exact Ep]|]. lia.
  - right. destruct Huser as (ua & Eni & _ & _ & Hua & Hub & Ho & Hob).
    assert (Hspua : bv_unsigned sp <= ua).
    { apply (Hus bs off ua Esrc E Hua); [lia|]. rewrite <- Eni. exact Hcell. }
    lia.
Qed.
Lemma owned_setz : forall (g : G) d d', s_z (g_strm g) = ZDef d -> dblocks d' = dblocks d ->
  owned dblocks iblocks (Some (set_z (ZDef d') g)) = owned dblocks iblocks (Some g).
Proof using.
  intros g d d' Ez Ed. cbn [owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs.
  cbn [set_z set_strm g_self g_size g_in g_out g_path g_msg g_strm s_z]. rewrite Ez, Ed. reflexivity.
Qed.
Lemma user_src_cell : forall m m' sp file (g : G) v,
  user_src usegs m sp file g -> bytes_at usegs m (file + GZ_OFF_STRM) (le8 v) ->
  bytes_at usegs m' (file + GZ_OFF_STRM) (le8 v) -> user_src usegs m' sp file g.
Proof using.
  intros m m' sp file g v H Hb Hb' bs off ua E1 E2 E3 E4 Hc.
  pose proof (le8_bytes_unique m' _ _ _ Hb' Hc) as E. subst v. exact (H bs off ua E1 E2 E3 E4 Hb).
Qed.
Lemma owned_defl : forall (g : G) d d' used outb, s_z (g_strm g) = ZDef d -> dblocks d' = dblocks d ->
  zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)) ->
  owned dblocks iblocks (Some (out_put outb (in_advance used (set_z (ZDef d') g)))) = owned dblocks iblocks (Some g).
Proof using.
  intros g d d' used outb Ez Ed El. cbn [owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs.
  cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_self g_size g_in g_out
       g_path g_msg g_strm b_ptr b_data s_z s_nout].
  rewrite Ez, Ed, El. reflexivity.
Qed.
Lemma fp_defl : forall (g : G) d d' used outb, s_z (g_strm g) = ZDef d -> dblocks d' = dblocks d ->
  zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)) ->
  gz_fp addr dblocks iblocks (out_put outb (in_advance used (set_z (ZDef d') g))) = gz_fp addr dblocks iblocks g.
Proof using.
  intros g d d' used outb Ez Ed El. unfold gz_fp.
  pose proof (owned_defl g d d' used outb Ez Ed El) as E. cbn [owned] in E. rewrite E. reflexivity.
Qed.
Lemma rel_defl : forall m m' (g : G) d d' used outb pi po nxt inp outp start skip ni no how eof past rst ao
                        pad0 pad1 p1' p2',
  let A := addr (g_self g) in
  comp_live g -> out_ok g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  rw_cells usegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  zlen (b_data (g_out g)) = g_size g ->
  keeps usegs (zkeep g inp outp (s_nout (g_strm g))) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  0 <= used <= s_ain (g_strm g) -> zlen outb <= s_aout (g_strm g) -> dblocks d' = dblocks d ->
  rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head (ni + used) (s_ain (g_strm g) - used) (d_tin d') (no + zlen outb)
                                         (s_aout (g_strm g) - zlen outb) (d_tout d') p1' p2') ->
  zrd (fl (gz_live g)) m' (A + GZ_OFF_STRM) d' ->
  u8arr usegs m' no (gz_bytes (lput (lsub (b_data (g_out g)) (s_nout (g_strm g)) (s_aout (g_strm g))) 0 outb)) ->
  gz_rel usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A
    (out_put outb (in_advance used (set_z (ZDef d') g))).
Proof using.
  intros m m' g d d' used outb pi po nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2' A
         Hcl Hout Hpi Hpo Ez Hhead Hf Hmem Hdisj Hrng Hol Hk Hus Hused Hob Ed Hzs Hzr Hwin.
  pose proof Hcl as (Hsz & Hmw & Hd0).
  destruct (Hout Hcl) as (Hxn & Hao0 & Hnao).
  pose proof Hf as (Hfi & Hfo & Hfx & Hfr & Hfrst & Hfsk & Hfni & Hfcl & Hf9).
  destruct (Hfi Hsz) as (pi' & Epi & Einp). rewrite Hpi in Epi. inversion Epi; subst pi'.
  assert (Hol' : out_live g) by (split; [exact Hsz| right; exact Hd0]).
  destruct (Hfo Hol') as (po' & Epo & Eoutp). rewrite Hpo in Epo. inversion Epo; subst po'.
  destruct (Hfcl Hcl) as (Eno & Eao).
  assert (Hlen : zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)))
    by (apply lput_len; lia).
  assert (Efp : gz_fp addr dblocks iblocks (out_put outb (in_advance used (set_z (ZDef d') g)))
                = gz_fp addr dblocks iblocks g) by (exact (fp_defl g d d' used outb Ez Ed Hlen)).
  exists nxt, inp, outp, start, skip, (ni + used), (no + zlen outb), (d_tin d'), (d_tout d'), how, eof, past, rst,
         (s_aout (g_strm g) - zlen outb), pad0, pad1, p1', p2'.
  split.
  { apply (rw_cells_agree usegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    unfold head_cells. rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  split; [exact Hzs|].
  split.
  { split; [exact Hfi|]. split; [exact Hfo|]. split; [exact Hfx|]. split; [exact Hfr|]. split; [exact Hfrst|].
    split; [exact Hfsk|].
    split.
    - cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain s_src].
      intros Ha. assert (Ha0 : s_ain (g_strm g) <> 0) by lia. specialize (Hfni Ha0). revert Hfni.
      destruct (s_src (g_strm g)) as [off|bs off]; cbv iota; [intros Hni; lia| intros _; exact I].
    - split.
      + intros _. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm
                       s_nout s_aout]. split; lia.
      +
        intros Hw. destruct (Hf9 Hw) as [Hf9a _].
        pose proof Hmem as (_ & _ & Huser9 & _).
        cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain s_src
             g_in g_size b_data].
        split; [| intros Hs0; exfalso; exact (Hsz Hs0)].
        intros _. specialize (Hf9a Hsz).
        destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [| exact I].
        destruct Hf9a as [[E1 E2] | (E1 & E2 & E3)].
        * left. split; [lia|].
          destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [Z0|Z0]; [lia|].
          specialize (Huser9 Z0). try rewrite Esrc in Huser9. lia.
        * right. lia. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (u8arr_agree usegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_out b_data
                     g_strm s_nout].
      rewrite (lput_split (b_data (g_out g)) (s_nout (g_strm g)) outb) by lia. rewrite gzbytes_app. apply u8arr_app. split.
      - pose proof (Hou Hol') as Ho.
        rewrite <- (firstn_skipn (Z.to_nat (s_nout (g_strm g))) (b_data (g_out g))), gzbytes_app in Ho.
        apply u8arr_app in Ho. destruct Ho as [Ho1 _].
        apply (u8arr_agree usegs m m' _ _ Ho1).
        eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| lia|].
        unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in *. lia.
      - unfold gz_bytes at 1. rewrite length_map, length_firstn.
        replace (outp + Z.of_nat (Nat.min (Z.to_nat (s_nout (g_strm g))) (length (b_data (g_out g))))) with no
          by (unfold zlen in *; lia).
        rewrite <- (lsub_tail _ _ (s_aout (g_strm g))) by (unfold zlen in *; lia).
        exact Hwin. }
    split.
    { rewrite Efp.
      cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain s_src
           g_in b_data].
      intros Ha. assert (Ha0 : s_ain (g_strm g) <> 0) by lia. specialize (Huser Ha0). revert Huser.
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; cbv iota.
      - intros [Ho Hob']. split; lia.
      - intros (ua & Eni & Hu8 & Hsep & Hua & Hub & Ho & Hob').
        exists ua. split; [lia|]. split.
        + apply (bytes_at_agree usegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
          exact (Hus bs off eq_refl Ha0 ua Eni Hua).
        + split; [exact Hsep|]. lia. }
    split.
    { apply (u8arr_agree usegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. change (g_msg g = Some (p, bs)) in Em. apply (u8arr_agree usegs m m' _ _ (Hmsg p bs Em)).
    eapply keeps_agree_iv; [exact Hk| unfold zkeep, msg_allocs; rewrite Em; right; right; right; right; left; reflexivity| cbn [fst snd]; lia|]. cbn [fst snd].
    unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_z].
    split; [exact Hzr| split; reflexivity]. }
  rewrite Efp. split; assumption.
Qed.
Lemma gz_ok_defl : forall (g : G) d' used outb, gz_ok g -> out_ok g -> comp_live g ->
  zlen (b_data (g_out g)) = g_size g -> 0 <= used <= s_ain (g_strm g) -> zlen outb <= s_aout (g_strm g) ->
  gz_ok (out_put outb (in_advance used (set_z (ZDef d') g))).
Proof using.
  intros g d' used outb Hok Hout Hcl Hol Hu Hob.
  destruct (Hout Hcl) as (Hxn & Hao0 & Hnao). pose proof Hcl as (Hsz & Hmw & Hd0).
  assert (Hlen : zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)))
    by (apply lput_len; lia).
  pose proof (Nat2Z.is_nonneg (length outb)) as Hob0.
  unfold gz_ok, out_live in *.
  cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_x g_mode g_fd g_path
       g_size g_want g_in g_out g_direct g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err
       g_strm s_ain s_nout s_aout b_data].
  destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                   H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  rewrite Hlen. unfold in_int, zlen in *. repeat split; try assumption; try lia.
Qed.
Lemma out_ok_defl : forall (g : G) d' used outb, out_ok g -> comp_live g -> zlen outb <= s_aout (g_strm g) ->
  out_ok (out_put outb (in_advance used (set_z (ZDef d') g))).
Proof using.
  intros g d' used outb Hout Hcl Hob _. destruct (Hout Hcl) as (Hxn & Hao0 & Hnao).
  pose proof (Nat2Z.is_nonneg (length outb)) as Hob0.
  cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_x g_size g_strm s_nout
       s_aout]. unfold zlen in *. lia.
Qed.
Lemma rel_setz : forall m m' (g : G) d d' pi po nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2',
  let A := addr (g_self g) in
  comp_live g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  rw_cells usegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps usegs (zkeep g inp outp (zlen (b_data (g_out g)))) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  dblocks d' = dblocks d ->
  rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) (d_tin d') no ao (d_tout d') p1' p2') ->
  zrd (fl (gz_live g)) m' (A + GZ_OFF_STRM) d' ->
  gz_rel usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (set_z (ZDef d') g).
Proof using.
  intros m m' g d d' pi po nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2' A
         Hcl Hpi Hpo Ez Hhead Hf Hmem Hdisj Hrng Hk Hus Ed Hzs Hzr.
  pose proof Hcl as (Hsz & Hmw & Hd0).
  pose proof Hf as (Hfi & Hfo & _).
  destruct (Hfi Hsz) as (pi' & Epi & Einp). rewrite Hpi in Epi. inversion Epi; subst pi'.
  assert (Hol' : out_live g) by (split; [exact Hsz| right; exact Hd0]).
  destruct (Hfo Hol') as (po' & Epo & Eoutp). rewrite Hpo in Epo. inversion Epo; subst po'.
  assert (Efp : gz_fp addr dblocks iblocks (set_z (ZDef d') g) = gz_fp addr dblocks iblocks g).
  { unfold gz_fp, gz_allocs, gz_owned, z_allocs. cbn [set_z set_strm g_self g_size g_in g_out g_path g_msg g_strm s_z].
    rewrite Ez, Ed. reflexivity. }
  exists nxt, inp, outp, start, skip, ni, no, (d_tin d'), (d_tout d'), how, eof, past, rst, ao, pad0, pad1, p1', p2'.
  split.
  { apply (rw_cells_agree usegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    unfold head_cells. rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  split; [exact Hzs|].
  split; [exact Hf|].
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (u8arr_agree usegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. apply (u8arr_agree usegs m m' _ _ (Hou Hol')).
      eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { rewrite Efp. intros Ha. specialize (Huser Ha). revert Huser.
      change (s_src (g_strm (set_z (ZDef d') g))) with (s_src (g_strm g)).
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact (fun H => H)|].
      intros (ua & Eni & Hu8 & Hsep & Hua & Hub & Ho & Hob'). exists ua. split; [exact Eni|].
      split; [| split; [exact Hsep| tauto]].
      apply (bytes_at_agree usegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
      exact (Hus bs off eq_refl Ha ua Eni Hua). }
    split.
    { apply (u8arr_agree usegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. change (g_msg g = Some (p, bs)) in Em. apply (u8arr_agree usegs m m' _ _ (Hmsg p bs Em)).
    eapply keeps_agree_iv;
      [exact Hk| unfold zkeep, msg_allocs; rewrite Em; right; right; right; right; left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate. cbn [set_z set_strm g_strm s_z]. split; [exact Hzr| split; reflexivity]. }
  rewrite Efp. split; assumption.
Qed.
Lemma ivs_disjoint_app : forall l1 l2,
  ivs_disjoint (l1 ++ l2) <->
  ivs_disjoint l1 /\ ivs_disjoint l2 /\ Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a) l2) l1.
Proof using.
  induction l1 as [|a l1 IH]; intros l2; cbn [app ivs_disjoint].
  - split; [intros H; split; [exact I| split; [exact H| constructor]]| intros (_ & H & _); exact H].
  - split.
    + intros [Ha H]. apply Forall_app in Ha. destruct Ha as [Ha1 Ha2]. apply IH in H. destruct H as (H1 & H2 & H3).
      split; [split; assumption|]. split; [exact H2|]. constructor; assumption.
    + intros ((Ha1 & H1) & H2 & H3). apply Forall_cons_iff in H3. destruct H3 as [Ha2 H3].
      split; [apply Forall_app; split; assumption|]. apply IH. split; [exact H1| split; assumption].
Qed.
Definition err_rest (g : G) (pi po : ptr) (d : DS) : list (ptr * Z) :=
  [(pi, zlen (b_data (g_in g))); (po, zlen (b_data (g_out g))); (fst (g_path g), zlen (snd (g_path g)) + 1)]
  ++ dblocks d.
Lemma fp_err_rest : forall (g : G) pi po d,
  fp_of addr (err_rest g pi po d)
  = [(addr pi, addr pi + zlen (b_data (g_in g))); (addr po, addr po + zlen (b_data (g_out g)));
     (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))] ++ fp_of addr (dblocks d).
Proof. intros. unfold err_rest, fp_of. rewrite map_app. reflexivity. Qed.
Lemma owned_err_perm : forall (g : G) pi po d, g_size g <> 0 -> b_ptr (g_in g) = Some pi ->
  b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  Permutation (owned dblocks iblocks (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ err_rest g pi po d).
Proof using.
  intros g pi po d Hs Hpi Hpo Ez. cbn [owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs, err_rest, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs), Hpi, Hpo, Ez. apply perm_skip. cbn [app].
  destruct (g_msg g) as [[q cs]|]; cbn [app]; [| reflexivity].
  eapply perm_trans; [apply perm_skip, perm_skip, perm_swap|].
  eapply perm_trans; [apply perm_skip, perm_swap|].
  apply perm_swap.
Qed.
Lemma gz_ok_err : forall (g g' : G) err, gz_ok g -> err_result g err g' -> in_int err -> gz_ok g'.
Proof using.
  intros g g' err Hok (h' & e' & mg' & -> & He & Hh) Herr.
  pose proof Hok as (Hhave & Hnext & Hpos & Hmd & Hfd & Hsz & Hwnt & Hdir & Hhw & Hst & Heo & Hpa & Hlv & Hstr &
                     Hrs & Hsk & Hsk2 & Her2 & Hai & Hno & Hao & Hil & Hol & Hpt & Hpl & ?Hag).
  unfold gz_ok, out_live in *.
  cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_again
       g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos].
  unfold in_int in *.
  destruct He as [He|He]; destruct Hh as [Hh|Hh]; subst e' h'; unfold Z_MEM_ERROR in *;
    repeat split; try lia; try assumption.
Qed.
Lemma rel_err_live : forall m m' (g g' : G) err pi po d nxt inp outp start skip ni no ti to how eof past rst ao
                            pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  comp_live g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps usegs ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (err_rest g pi po d)) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  err_result g err g' ->
  (forall bs0 off0, s_src (g_strm g) = SrcUser bs0 off0 -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off0 -> forall p bs, g_msg g' = Some (p, bs) -> addr p + zlen bs + 1 <= ua) ->
  rw_cells usegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr usegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((A, A + GZ_STATE_SIZE) :: fp_of addr (err_rest g pi po d))) ->
  gz_rel usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
Proof using Hzrd_keep.
  intros m m' g g' err pi po d nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hcl Hpi Hpo Ez Hzs Hf Hmem Hz Hdisj Hrng Hk Hus Her Hulo Hhead' Hmsg'.
  pose proof Hcl as (Hsz & Hmw & Hd0).
  pose proof Hf as (Hfi & Hfo & _).
  destruct (Hfi Hsz) as (pi' & Epi & Einp). rewrite Hpi in Epi. inversion Epi; subst pi'.
  assert (Hol' : out_live g) by (split; [exact Hsz| right; exact Hd0]).
  destruct (Hfo Hol') as (po' & Epo & Eoutp). rewrite Hpo in Epo. inversion Epo; subst po'.
  subst inp outp.
  destruct Her as (h' & e' & mg' & -> & He & Hh).
  set (pre := [(A, A + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
               (addr po, addr po + zlen (b_data (g_out g)));
               (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]).
  assert (Efp : gz_fp addr dblocks iblocks g = pre ++ (fp_of addr (msg_allocs g) ++ fp_of addr (dblocks d)))
    by (rewrite (gz_fp_live g pi po d Hsz Hpi Hpo Ez); reflexivity).
  assert (Efp' : gz_fp addr dblocks iblocks (set_msg mg' (set_err e' (set_have h' g)))
                 = pre ++ (fp_of addr (msg_allocs (set_msg mg' (set_err e' (set_have h' g)))) ++ fp_of addr (dblocks d)))
    by (rewrite (gz_fp_live (set_msg mg' (set_err e' (set_have h' g))) pi po d Hsz Hpi Hpo Ez); reflexivity).
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply ivs_disjoint_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply ivs_disjoint_app in Drest. destruct Drest as (_ & Ddbl & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Rdbl].
  assert (Dxd : Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a) (fp_of addr (dblocks d))) pre).
  { eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha). }
  assert (Hm' : forall q cs, mg' = Some (q, cs) ->
            Forall (fun iv => addr q + zlen cs + 1 <= fst iv \/ snd iv <= addr q) (pre ++ fp_of addr (dblocks d))
            /\ 0 < addr q /\ addr q + zlen cs + 1 < 2 ^ 63).
  { intros q cs Em. subst mg'. destruct (Hmsg' q cs eq_refl) as (_ & Hq1 & Hq2 & Hq3).
    split; [exact Hq3| split; assumption]. }
  exists nxt, (addr pi), (addr po), start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split.
  { apply (rw_cells_agree usegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split; [intros Hol _; apply Hf3; [exact Hol| intros Hr; exfalso; rewrite Hmw in Hr; unfold GZ_WRITE, GZ_READ in Hr;
                                       discriminate]|].
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (u8arr_agree usegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. apply (u8arr_agree usegs m m' _ _ (Hou Hol')).
      eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Ha. specialize (Huser Ha). revert Huser.
      change (s_src (g_strm (set_msg mg' (set_err e' (set_have h' g))))) with (s_src (g_strm g)).
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact (fun H => H)|].
      intros (ua & Eni & Hu8 & Hsep & Hua & Hub & Ho & Hob').
      exists ua. split; [exact Eni|]. split.
      - apply (bytes_at_agree usegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
        exact (Hus bs off eq_refl Ha ua Eni Hua).
      - split; [| tauto].
        rewrite Efp in Hsep. apply Forall_app in Hsep. destruct Hsep as [Spre Srest]. apply Forall_app in Srest.
        destruct Srest as [_ Sdbl].
        rewrite Efp'. apply Forall_app. split; [exact Spre|]. apply Forall_app. split; [| exact Sdbl].
        unfold msg_allocs. cbn [set_msg set_err set_have set_x g_msg].
        destruct mg' as [[q cs]|] eqn:Emg; [| constructor].
        cbn [fp_of map fst snd]. constructor; [| constructor]. cbn [fst snd].
        pose proof (Hulo bs off eq_refl Ha ua Eni q cs eq_refl). lia. }
    split.
    { apply (u8arr_agree usegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. exact (proj1 (Hmsg' p bs Em)). }
  split.
  { unfold gz_zstate in Hz |- *. cbn [set_msg set_err set_have set_x g_strm]. rewrite Ez in Hz |- *.
    destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
    apply (Hzrd_keep _ m m' _ d Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
    apply Forall_cons.
    - exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
      unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
      right. unfold err_rest, fp_of. rewrite map_app. apply in_or_app. right. exact Hiv. }
  rewrite Efp'. unfold msg_allocs. cbn [set_msg set_err set_have set_x g_msg].
  split.
  - apply ivs_disjoint_app. split; [exact Dpre|]. split.
    + apply ivs_disjoint_app. split; [destruct mg' as [[q cs]|]; cbn; [split; [constructor| exact I]| exact I]|].
      split; [exact Ddbl|].
      destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
      constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs & _ & _).
      apply Forall_app in Hs. destruct Hs as [_ Hs]. eapply Forall_impl; [| exact Hs].
      intros b Hb. cbn [fst snd] in Hb |- *. lia.
    + rewrite Forall_forall. intros a Ha. apply Forall_app. split.
      * destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
        constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs & _ & _).
        rewrite Forall_forall in Hs. specialize (Hs a ltac:(apply in_or_app; left; exact Ha)). cbn [fst snd]. lia.
      * rewrite Forall_forall in Dxd. exact (Dxd a Ha).
  - apply Forall_app. split; [exact Rpre|]. apply Forall_app. split; [| exact Rdbl].
    destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
    constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (_ & Hq1 & Hq2). cbn [fst snd]. lia.
Qed.

(**      what gz_error keeps of ANY write handle with buffers (direct or not, whatever its stream state): [in], [out]
    if allocated, the path and the stream's blocks; and the handle relation after gz_error at that footprint. *)
Definition err_rest_g (g : G) : list (ptr * Z) :=
  buf_allocs (g_in g) ++ buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
    :: z_allocs dblocks iblocks g.

Definition err_pre_g (g : G) : list (Z * Z) :=
  fp_of addr ((g_self g, GZ_STATE_SIZE) :: buf_allocs (g_in g) ++ buf_allocs (g_out g)
              ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]).

Lemma gz_fp_err_g : forall (g : G), g_size g <> 0 ->
  gz_fp addr dblocks iblocks g
  = err_pre_g g ++ (fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g)).
Proof.
  intros g Hs. unfold gz_fp, gz_allocs, gz_owned, err_pre_g, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs). unfold fp_of. cbn [map app]. rewrite ?map_app. cbn [map app].
  rewrite <- ?app_assoc. cbn [app]. rewrite ?map_app. reflexivity.
Qed.

Lemma err_rest_g_fp : forall (g : G),
  fp_of addr (err_rest_g g)
  = fp_of addr (buf_allocs (g_in g) ++ buf_allocs (g_out g) ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
    ++ fp_of addr (z_allocs dblocks iblocks g).
Proof.
  intros g. unfold err_rest_g, fp_of. rewrite ?map_app. cbn [map app]. rewrite ?map_app. rewrite <- ?app_assoc.
  cbn [app]. reflexivity.
Qed.

Lemma rel_err_gen : forall m m' (g g' : G) err nxt inp outp start skip ni no ti to how eof past rst ao
                           pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  g_size g <> 0 -> g_mode g = GZ_WRITE ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps usegs ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (err_rest_g g)) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  err_result g err g' ->
  (forall bs0 off0, s_src (g_strm g) = SrcUser bs0 off0 -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off0 -> forall p bs, g_msg g' = Some (p, bs) -> addr p + zlen bs + 1 <= ua) ->
  rw_cells usegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr usegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((A, A + GZ_STATE_SIZE) :: fp_of addr (err_rest_g g))) ->
  gz_rel usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
Proof.
  intros m m' g g' err nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hsz Hmw Hzs Hf Hmem Hz Hdisj Hrng Hk Hus Her Hulo Hhead' Hmsg'.
  pose proof Hf as (Hfi & Hfo & _).
  destruct Her as (h' & e' & mg' & -> & He & Hh).
  set (pre := err_pre_g g). set (zz := fp_of addr (z_allocs dblocks iblocks g)).
  pose proof (gz_fp_err_g g Hsz) as Efp. fold pre zz in Efp.
  assert (Efp' : gz_fp addr dblocks iblocks (set_msg mg' (set_err e' (set_have h' g)))
                 = pre ++ (fp_of addr (msg_allocs (set_msg mg' (set_err e' (set_have h' g)))) ++ zz))
    by exact (gz_fp_err_g (set_msg mg' (set_err e' (set_have h' g))) Hsz).
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply ivs_disjoint_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply ivs_disjoint_app in Drest. destruct Drest as (_ & Dzz & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Rzz].
  assert (Dxz : Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a) zz) pre).
  { eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha). }
  (* every interval of [err_rest_g g] is kept *)
  assert (Krest : forall iv, In iv (fp_of addr (err_rest_g g)) -> In iv
                    ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (err_rest_g g))) by (intros iv Hiv; right; exact Hiv).
  assert (Hm' : forall q cs, mg' = Some (q, cs) ->
            Forall (fun iv => addr q + zlen cs + 1 <= fst iv \/ snd iv <= addr q) (pre ++ zz)
            /\ 0 < addr q /\ addr q + zlen cs + 1 < 2 ^ 63).
  { intros q cs Em. subst mg'. destruct (Hmsg' q cs eq_refl) as (_ & Hq1 & Hq2 & Hq3).
    split; [| split; assumption].
    unfold pre, err_pre_g, zz. fold A. rewrite err_rest_g_fp in Hq3.
    unfold fp_of in Hq3 |- *. cbn [map] in Hq3 |- *. exact Hq3. }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split.
  { apply (rw_cells_agree usegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split; [intros Hol _; apply Hf3; [exact Hol| intros Hr; exfalso; rewrite Hmw in Hr; unfold GZ_WRITE, GZ_READ in Hr;
                                       discriminate]|].
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. destruct (Hfi Hsz) as (pi & Epi & ->). apply (u8arr_agree usegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv;
        [exact Hk| right; unfold err_rest_g, buf_allocs at 1; rewrite Epi; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Hol. destruct (Hfo Hol) as (po & Epo & ->). apply (u8arr_agree usegs m m' _ _ (Hou Hol)).
      eapply keeps_agree_iv;
        [exact Hk
        | right; unfold err_rest_g, fp_of; rewrite !map_app; apply in_or_app; right; apply in_or_app; left;
          unfold buf_allocs; rewrite Epo; left; reflexivity
        | cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Ha. specialize (Huser Ha). revert Huser.
      change (s_src (g_strm (set_msg mg' (set_err e' (set_have h' g))))) with (s_src (g_strm g)).
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact (fun H => H)|].
      intros (ua & Eni & Hu8 & Hsep & Hua & Hub & Ho & Hob').
      exists ua. split; [exact Eni|]. split.
      - apply (bytes_at_agree usegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
        exact (Hus bs off eq_refl Ha ua Eni Hua).
      - split; [| tauto].
        rewrite Efp in Hsep. apply Forall_app in Hsep. destruct Hsep as [Spre Srest]. apply Forall_app in Srest.
        destruct Srest as [_ Szz].
        rewrite Efp'. apply Forall_app. split; [exact Spre|]. apply Forall_app. split; [| exact Szz].
        unfold msg_allocs. cbn [set_msg set_err set_have set_x g_msg].
        destruct mg' as [[q cs]|] eqn:Emg; [| constructor].
        cbn [fp_of map fst snd]. constructor; [| constructor]. cbn [fst snd].
        pose proof (Hulo bs off eq_refl Ha ua Eni q cs eq_refl). lia. }
    split.
    { apply (u8arr_agree usegs m m' _ _ Hpath).
      eapply keeps_agree_iv;
        [exact Hk
        | right; unfold err_rest_g, fp_of; rewrite !map_app; apply in_or_app; right; apply in_or_app; right;
          left; reflexivity
        | cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. exact (proj1 (Hmsg' p bs Em)). }
  split.
  { unfold gz_zstate in Hz |- *. cbn [set_msg set_err set_have set_x g_strm].
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. apply (rw_cells_agree usegs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact Hk| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzrd_keep _ m m' _ d Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
        unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. rewrite err_rest_g_fp. apply in_or_app. right. unfold z_allocs. rewrite Ez. exact Hiv.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri_keep m m' _ i Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
        unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. rewrite err_rest_g_fp. apply in_or_app. right. unfold z_allocs. rewrite Ez. exact Hiv. }
  rewrite Efp'. unfold msg_allocs. cbn [set_msg set_err set_have set_x g_msg].
  split.
  - apply ivs_disjoint_app. split; [exact Dpre|]. split.
    + apply ivs_disjoint_app. split; [destruct mg' as [[q cs]|]; cbn; [split; [constructor| exact I]| exact I]|].
      split; [exact Dzz|].
      destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
      constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs & _ & _).
      apply Forall_app in Hs. destruct Hs as [_ Hs]. eapply Forall_impl; [| exact Hs].
      intros b Hb. cbn [fst snd] in Hb |- *. lia.
    + rewrite Forall_forall. intros a Ha. apply Forall_app. split.
      * destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
        constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs & _ & _).
        rewrite Forall_forall in Hs. specialize (Hs a ltac:(apply in_or_app; left; exact Ha)). cbn [fst snd]. lia.
      * rewrite Forall_forall in Dxz. exact (Dxz a Ha).
  - apply Forall_app. split; [exact Rpre|]. apply Forall_app. split; [| exact Rzz].
    destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
    constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (_ & Hq1 & Hq2). cbn [fst snd]. lia.
Qed.

(**       [rel_err_gen] for a stale handle at [gz_rel_e] (no caller's buffer to keep). *)
Lemma rel_err_s : forall m m' (g g' : G) err nxt inp outp start skip ni no ti to how eof past rst ao
                         pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  g_size g <> 0 -> g_mode g = GZ_WRITE -> in_short g = true ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem_e usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps usegs ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (err_rest_g g)) m m' ->
  err_result g err g' ->
  rw_cells usegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr usegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((A, A + GZ_STATE_SIZE) :: fp_of addr (err_rest_g g))) ->
  gz_rel_e usegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
Proof.
  intros m m' g g' err nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hsz Hmw Hsh Hzs Hf Hmem Hz Hdisj Hrng Hk Her Hhead' Hmsg'.
  pose proof Hf as (Hfi & Hfo & _).
  destruct Her as (h' & e' & mg' & -> & He & Hh).
  set (pre := err_pre_g g). set (zz := fp_of addr (z_allocs dblocks iblocks g)).
  pose proof (gz_fp_err_g g Hsz) as Efp. fold pre zz in Efp.
  assert (Efp' : gz_fp addr dblocks iblocks (set_msg mg' (set_err e' (set_have h' g)))
                 = pre ++ (fp_of addr (msg_allocs (set_msg mg' (set_err e' (set_have h' g)))) ++ zz))
    by exact (gz_fp_err_g (set_msg mg' (set_err e' (set_have h' g))) Hsz).
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply ivs_disjoint_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply ivs_disjoint_app in Drest. destruct Drest as (_ & Dzz & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Rzz].
  assert (Dxz : Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a) zz) pre).
  { eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha). }
  assert (Hm' : forall q cs, mg' = Some (q, cs) ->
            Forall (fun iv => addr q + zlen cs + 1 <= fst iv \/ snd iv <= addr q) (pre ++ zz)
            /\ 0 < addr q /\ addr q + zlen cs + 1 < 2 ^ 63).
  { intros q cs Em. subst mg'. destruct (Hmsg' q cs eq_refl) as (_ & Hq1 & Hq2 & Hq3).
    split; [| split; assumption].
    unfold pre, err_pre_g, zz. fold A. rewrite err_rest_g_fp in Hq3.
    unfold fp_of in Hq3 |- *. cbn [map] in Hq3 |- *. exact Hq3. }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split.
  { apply (rw_cells_agree usegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split; [intros Hol _; apply Hf3; [exact Hol| intros Hr; exfalso; rewrite Hmw in Hr; unfold GZ_WRITE, GZ_READ in Hr;
                                       discriminate]|].
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. destruct (Hfi Hsz) as (pi & Epi & ->). apply (u8arr_agree usegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv;
        [exact Hk| right; unfold err_rest_g, buf_allocs at 1; rewrite Epi; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Hol. destruct (Hfo Hol) as (po & Epo & ->). apply (u8arr_agree usegs m m' _ _ (Hou Hol)).
      eapply keeps_agree_iv;
        [exact Hk
        | right; unfold err_rest_g, fp_of; rewrite !map_app; apply in_or_app; right; apply in_or_app; left;
          unfold buf_allocs; rewrite Epo; left; reflexivity
        | cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _ Hl. change (in_short g = false) in Hl. rewrite Hsh in Hl. discriminate Hl. }
    split.
    { apply (u8arr_agree usegs m m' _ _ Hpath).
      eapply keeps_agree_iv;
        [exact Hk
        | right; unfold err_rest_g, fp_of; rewrite !map_app; apply in_or_app; right; apply in_or_app; right;
          left; reflexivity
        | cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. exact (proj1 (Hmsg' p bs Em)). }
  split.
  { unfold gz_zstate in Hz |- *. cbn [set_msg set_err set_have set_x g_strm].
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. apply (rw_cells_agree usegs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact Hk| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzrd_keep _ m m' _ d Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
        unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. rewrite err_rest_g_fp. apply in_or_app. right. unfold z_allocs. rewrite Ez. exact Hiv.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri_keep m m' _ i Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
        unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. rewrite err_rest_g_fp. apply in_or_app. right. unfold z_allocs. rewrite Ez. exact Hiv. }
  rewrite Efp'. unfold msg_allocs. cbn [set_msg set_err set_have set_x g_msg].
  split.
  - apply ivs_disjoint_app. split; [exact Dpre|]. split.
    + apply ivs_disjoint_app. split; [destruct mg' as [[q cs]|]; cbn; [split; [constructor| exact I]| exact I]|].
      split; [exact Dzz|].
      destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
      constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs & _ & _).
      apply Forall_app in Hs. destruct Hs as [_ Hs]. eapply Forall_impl; [| exact Hs].
      intros b Hb. cbn [fst snd] in Hb |- *. lia.
    + rewrite Forall_forall. intros a Ha. apply Forall_app. split.
      * destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
        constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs & _ & _).
        rewrite Forall_forall in Hs. specialize (Hs a ltac:(apply in_or_app; left; exact Ha)). cbn [fst snd]. lia.
      * rewrite Forall_forall in Dxz. exact (Dxz a Ha).
  - apply Forall_app. split; [exact Rpre|]. apply Forall_app. split; [| exact Rzz].
    destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
    constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (_ & Hq1 & Hq2). cbn [fst snd]. lia.
Qed.

End Gen.
Arguments rel_err_s {fl}.
Arguments gz_rel_keep_s {fl}.
Arguments rel_err_gen {fl}.
Arguments gz_rel_keep {fl}.
Arguments rel_in_advance {fl}.
Arguments gz_zstate_munch {fl}.
Arguments rel_hz {fl}.
Arguments rel_again {fl}.
Arguments rel_again_s {fl}.
Arguments rel_defl {fl}.
Arguments rel_setz {fl}.
Arguments rel_err_live {fl}.

(**      the generic error footprint ([err_rest_g]): what a write handle with buffers owns, as gz_error's [Orest]
    splits it, and its state block apart from the rest. *)
Lemma owned_err_perm_g : forall (g : G), g_size g <> 0 ->
  Permutation (owned dblocks iblocks (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ err_rest_g g).
Proof.
  intros g Hs. cbn [owned]. unfold gz_allocs, gz_owned, err_rest_g, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs). apply perm_skip. cbn [app]. rewrite <- !app_assoc.
  eapply perm_trans; [apply Permutation_app_head, Permutation_app_head, Permutation_middle|].
  eapply perm_trans; [apply Permutation_app_head, Permutation_app_swap_app|].
  apply Permutation_app_swap_app.
Qed.

Lemma err_rest_g_sep : forall (g : G), g_size g <> 0 -> ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g)) (fp_of addr (err_rest_g g)).
Proof.
  intros g Hs Hd. rewrite (gz_fp_err_g g Hs) in Hd.
  assert (E : err_pre_g g = [(addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)]
                            ++ fp_of addr (buf_allocs (g_in g) ++ buf_allocs (g_out g)
                                           ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])) by reflexivity.
  rewrite E, <- app_assoc in Hd.
  apply ivs_disjoint_app in Hd. destruct Hd as (_ & _ & Dx).
  apply Forall_inv in Dx. cbn [fst snd] in Dx.
  apply Forall_app in Dx. destruct Dx as [D1 D2]. apply Forall_app in D2. destruct D2 as [_ D3].
  rewrite err_rest_g_fp. apply Forall_app. split; [exact D1| exact D3].
Qed.

Lemma gzw_unsigned : forall v, bv_unsigned (gzw v) = v mod 2 ^ 64.
Proof. intros v. unfold gzw. rewrite unsigned_lit_wrap. apply Z.mod_mod. lia. Qed.
Lemma bytes_at_nil : forall m a, 0 <= a <= 2 ^ 64 -> bytes_at usegs m a [].
Proof. intros m a Ha. unfold bytes_at. cbn [length]. split; [lia| split; [lia| intros i Hi; lia]]. Qed.
Lemma owned_reset : forall (g : G) v, owned dblocks iblocks (Some (set_reset v g)) = owned dblocks iblocks (Some g).
Proof using.
  intros g v. cbn [owned]. unfold set_reset, gz_allocs, gz_owned, z_allocs.
  cbn [g_self g_size g_in g_out g_path g_msg g_strm]. reflexivity.
Qed.
Lemma gz_ok_reset : forall (g : G) v, gz_ok g -> in_int v -> gz_ok (set_reset v g).
Proof using.
  intros g v Hok Hv. unfold gz_ok, out_live in *.
  cbn [set_reset g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_again g_start g_eof g_past g_level
       g_strategy g_reset g_skip g_seek g_err g_strm].
  destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                   H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  unfold in_int in *. repeat split; try assumption; try lia.
Qed.
Lemma gz_ok_outreset : forall (g : G), gz_ok g -> gz_ok (set_xnext 0 (set_nout 0 (set_aout (g_size g) g))).
Proof using.
  intros g Hok. unfold gz_ok, out_live in *.
  cbn [set_xnext set_nout set_aout set_x set_strm g_x x_have x_next x_pos g_mode g_fd g_path g_size g_want g_in g_out
       g_direct g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm s_ain s_nout s_aout].
  destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                   H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  unfold in_int in *. repeat split; try assumption; try lia.
Qed.
Lemma mod64_neg2 : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> v mod 2 ^ 64 = 18446744073709551614 -> v = -2.
Proof using.
  intros v Hv E. destruct (Z_lt_le_dec v 0) as [Hn|Hp].
  - replace (v mod 2 ^ 64) with (v + 2 ^ 64) in E by (apply Z.mod_unique with (-1); lia). lia.
  - rewrite Z.mod_small in E by lia. lia.
Qed.
Lemma defl_in_sep : forall m (g : G) pi po d inp outp nxt start skip ni no how eof past rst ao,
  comp_live g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= s_ain (g_strm g) -> out_ok g ->
  zlen (b_data (g_out g)) = g_size g ->
  in_avail g = [] \/ ni + zlen (in_avail g) <= addr po + s_nout (g_strm g)
  \/ addr po + s_nout (g_strm g) + s_aout (g_strm g) <= ni.
Proof using.
  intros m g pi po d inp outp nxt start skip ni no how eof past rst ao Hcl Hpi Hpo Ez Hf Hmem Hdisj Ha0 Hout Hol.
  destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [left; exact (in_avail_nil g E)|]. right.
  rewrite (in_avail_len m g inp outp ni Hmem E Ha0).
  pose proof Hcl as (Hsz & Hmw & Hd0). destruct (Hout Hcl) as (Hxn & Hao0 & Hnao).
  pose proof Hdisj as Hd. rewrite (gz_fp_live g pi po d Hsz Hpi Hpo Ez) in Hd. cbn [ivs_disjoint] in Hd.
  destruct Hd as (_ & Din & _). apply Forall_cons_iff in Din. destruct Din as [Dio _]. cbn [fst snd] in Dio.
  destruct Hf as (Hfi & _ & _ & _ & _ & _ & Hfni & _). destruct Hmem as (_ & _ & Huser & _ & _).
  specialize (Hfni E). specialize (Huser E).
  destruct (Hfi Hsz) as (p & Ep & Einp). rewrite Hpi in Ep. inversion Ep; subst p.
  destruct (s_src (g_strm g)) as [off|bs off].
  - destruct Huser as [Ho Hob]. unfold zlen in *. lia.
  - destruct Huser as (ua & Eni & _ & Hsep & Hua & Hub & Ho & Hob).
    rewrite (gz_fp_live g pi po d Hsz Hpi Hpo Ez) in Hsep.
    apply Forall_cons_iff in Hsep. destruct Hsep as [_ Hsep]. apply Forall_cons_iff in Hsep. destruct Hsep as [_ Hsep].
    apply Forall_cons_iff in Hsep. destruct Hsep as [Huo _]. cbn [fst snd] in Huo. unfold zlen in *. lia.
Qed.
Lemma ni_range : forall m (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) -> g_size g <> 0 ->
  s_ain (g_strm g) <> 0 -> 0 < s_ain (g_strm g) -> 0 <= ni < 2 ^ 63.
Proof using.
  intros m g inp outp nxt start skip ni no how eof past rst ao Hf Hmem Hrng Hsz Ha Ha0.
  destruct Hf as (Hfi & _ & _ & _ & _ & _ & Hfni & _). destruct Hmem as (_ & _ & Huser & _ & _).
  specialize (Hfni Ha). specialize (Huser Ha).
  destruct (s_src (g_strm g)) as [off|bs off].
  - destruct Huser as [Ho Hob]. destruct (Hfi Hsz) as (p & Ep & Einp).
    assert (Hin : In (addr p, addr p + zlen (b_data (g_in g))) (gz_fp addr dblocks iblocks g))
      by (right; apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hsz| exact Ep]).
    rewrite Forall_forall in Hrng. specialize (Hrng _ Hin). cbn [fst snd] in Hrng. lia.
  - destruct Huser as (ua & Eni & _ & _ & Hua & Hub & Ho & Hob). lia.
Qed.
Lemma ni_norm : forall m (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) -> g_size g <> 0 ->
  0 <= s_ain (g_strm g) ->
  gz_fields addr g inp outp nxt start skip (ni mod 2 ^ 64) no how eof past rst ao
  /\ gz_mem usegs addr dblocks iblocks m g inp outp (ni mod 2 ^ 64).
Proof using.
  intros m g inp outp nxt start skip ni no how eof past rst ao Hf Hmem Hrng Hsz Ha0.
  destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E].
  - destruct Hf as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). destruct Hmem as (M1 & M2 & M3 & M4 & M5).
    split.
    + split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
      split; [exact H6|]. split; [intros Hne; exfalso; exact (Hne E)|]. split; [exact H8|].
      intros Hw. destruct (H9 Hw) as [H9a H9b]. split; [| exact H9b].
      intros Hs. specialize (H9a Hs). destruct (H1 Hs) as (p & Ep & Einp).
      assert (Hin : In (addr p, addr p + zlen (b_data (g_in g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
      rewrite Forall_forall in Hrng. specialize (Hrng _ Hin). cbn [fst snd] in Hrng.
      destruct (s_src (g_strm g)) as [off|bs off]; [| exact I].
      destruct H9a as [[E1 E2] | (E1 & E2 & E3)].
      * left. split; [| exact E2]. rewrite E1. apply Z.mod_small. lia.
      * right. rewrite E1. split; [reflexivity| split; assumption].
    + split; [exact M1|]. split; [exact M2|]. split; [intros Hne; exfalso; exact (Hne E)|]. split; [exact M4| exact M5].
  - pose proof (ni_range m g inp outp nxt start skip ni no how eof past rst ao Hf Hmem Hrng Hsz E ltac:(lia)) as Hr.
    rewrite Z.mod_small by lia. split; assumption.
Qed.
Definition ck (g gh : G) : Prop :=
  g_direct gh = g_direct g /\ x_pos (g_x gh) = x_pos (g_x g) /\ g_seek gh = g_seek g /\ g_skip gh = g_skip g
  /\ (g_size g <> 0 -> g_size gh = g_size g) /\ (src_ok g -> room_ok g -> src_ok gh /\ room_ok gh)
  /\ src_keep g gh
  (* P1c: w_back's two appended clauses *)
  /\ (src_in g -> src_in gh) /\ (size_want g -> size_want gh)
  (* gz_comp_stmtE1 (               15:11Z YES, form (a)): avail_in only goes down *)
  /\ s_ain (g_strm gh) <= s_ain (g_strm g).

Lemma ck_refl : forall g, ck g g.
Proof using.
  intros g. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [tauto|]. split; [intros bs off E; right; exists off; exact E|].
  split; [tauto|]. split; [tauto| lia].
Qed.
Lemma ck_same : forall g gh gh', ck g gh ->
  x_pos (g_x gh') = x_pos (g_x gh) -> g_seek gh' = g_seek gh -> g_skip gh' = g_skip gh -> g_size gh' = g_size gh ->
  s_ain (g_strm gh') = s_ain (g_strm gh) -> s_src (g_strm gh') = s_src (g_strm gh) -> g_direct gh' = g_direct gh ->
  g_want gh' = g_want gh ->
  ck g gh'.
Proof.
  intros g gh gh' (E0 & E1 & E2 & E3 & E4 & H & Hk & Hsi & Hsw & Hal) F1 F2 F3 F4 F5 F6 F7 F8.
  split; [congruence|].
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [intros Hs; rewrite F4; exact (E4 Hs)|].
  split.
  - intros Hs Hr. destruct (H Hs Hr) as [Hs' Hr']. unfold src_ok, room_ok, in_off in *.
    rewrite F5, F6, F4. split; [exact Hs'| exact Hr'].
  - split; [intros bs off E; unfold src_keep in Hk; rewrite F5, F6; exact (Hk bs off E)|].
    split; [intros Hi; destruct (Hsi Hi) as [o Eo]; exists o; rewrite F6; exact Eo|].
    split; [intros Hw; unfold size_want in *; rewrite F4, F8; exact (Hsw Hw)| rewrite F5; exact Hal].
Qed.
Lemma ck_adv : forall g gh k, ck g gh -> 0 <= k <= s_ain (g_strm gh) -> ck g (in_advance k gh).
Proof.
  intros g gh k (E0 & E1 & E2 & E3 & E4 & H & Hkp & Hsi & Hsw & Hal) Hk.
  split; [exact E0|]. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|].
  split.
  - intros Hs Hr. destruct (H Hs Hr) as [Hs' Hr']. unfold src_ok, room_ok, in_off, in_advance in *.
    revert Hs' Hr'. destruct (s_src (g_strm gh)) as [off|bs off]; cbn; intros Hs' Hr'.
    + split; [intros _; exists (off + k); reflexivity|]. intros Hsz Ha. specialize (Hr' Hsz ltac:(lia)). lia.
    + split.
      * intros Ha. destruct (Hs' ltac:(lia)) as [o Eo]. discriminate Eo.
      * intros Hsz Ha. destruct (Hs' ltac:(lia)) as [o Eo]. discriminate Eo.
  - split.
    + intros bs off E. destruct (Hkp bs off E) as [Ea| [off' Eo]].
      * left. unfold in_advance. cbn. destruct (s_src (g_strm gh)); cbn; lia.
      * right. exists (off' + k). unfold in_advance. rewrite Eo. reflexivity.
    + split; [intros Hi; destruct (Hsi Hi) as [o Eo]; exists (o + k); unfold in_advance; cbn; rewrite Eo;
              reflexivity|].
      split; [exact Hsw| unfold in_advance; cbn; lia].
Qed.
Lemma ck_defl : forall g gh z k bs, ck g gh -> 0 <= k <= s_ain (g_strm gh) ->
  ck g (out_put bs (in_advance k (set_z z gh))).
Proof using.
  intros g gh z k bs H Hk.
  apply (ck_same g (in_advance k (set_z z gh))); [| reflexivity ..].
  apply ck_adv; [| exact Hk]. apply (ck_same g gh); [exact H| reflexivity ..].
Qed.
Lemma ck_ain0 : forall g gh, g_size g = 0 ->
  x_pos (g_x gh) = x_pos (g_x g) -> g_seek gh = g_seek g -> g_skip gh = g_skip g -> g_direct gh = g_direct g ->
  s_src (g_strm gh) = s_src (g_strm g) -> size_want gh ->
  s_ain (g_strm gh) = 0 -> 0 <= s_ain (g_strm g) -> ck g gh.
Proof.
  intros g gh Hs0 E1 E2 E3 E0 Esr Hsw Ea Ega. split; [exact E0|]. split; [exact E1|]. split; [exact E2|].
  split; [exact E3|].
  split; [intros Hs; exfalso; exact (Hs Hs0)|].
  split.
  { intros _ _. unfold src_ok, room_ok. rewrite Ea. split; [intros Hc; exfalso; exact (Hc eq_refl)|].
    intros _ Hc. exfalso. exact (Hc eq_refl). }
  split; [intros bs off _; left; exact Ea|].
  split; [intros [o Eo]; exists o; rewrite Esr; exact Eo|].
  split; [intros _; exact Hsw| lia].
Qed.

(** gz_comp's frame (entry [sp], the ten saved registers of 1.4: s0-s8 and ra in 80 bytes), and the handle [gh] in
    state [st] and memory [mm]: what holds at every point of its body between calls: [cinv_u8] below (the plain
    text's [cinv] without its unused s9; S6: every [cinv] of the E rows is [cinv_u8] here).  [fl]: the stream's flag
    in the handle relation (the identity outside the deflate loop). *)

(** The handle relation at another flag function that agrees at the handle's [reset]. *)
Lemma rel_fl_mono : forall (fl1 fl2 : bool -> bool) m A (g : G),
  gz_rel usegs addr (fun r => zrd (fl1 r)) zri d_tin d_tout i_tin i_tout dblocks iblocks m A g ->
  (forall S d, zrd (fl1 (gz_live g)) m S d -> zrd (fl2 (gz_live g)) m S d) ->
  gz_rel usegs addr (fun r => zrd (fl2 r)) zri d_tin d_tout i_tin i_tout dblocks iblocks m A g.
Proof using.
  intros fl1 fl2 m A g H Hf.
  destruct H as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                 p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hfields|]. split; [exact Hmem|].
  split; [| split; assumption].
  unfold gz_zstate in Hz |- *. destruct (s_z (g_strm g)) as [|d|i]; [exact Hz| |exact Hz].
  destruct Hz as (Hzr & Eti & Eto). split; [exact (Hf _ _ Hzr)| split; assumption].
Qed.
Definition cinv_u8 (fl : bool -> bool) (ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 : word) (c : Cl) (s : St) (m : mem)
    (lo file : Z) (g gh : G) (st : St) (mm : mem) : Prop :=
  ck g gh
  /\ env c st mm (owned dblocks iblocks (Some gh)) (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo
  /\ frame c s st m mm sp []
  /\ (rw_cells usegs mm (bv_unsigned sp + -80)
                  [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
  /\ file = addr (g_self gh) /\ g_fd gh = g_fd g /\ g_mode gh = GZ_WRITE
  /\ gz_rel usegs addr (fun r => zrd (fl r)) zri d_tin d_tout i_tin i_tout dblocks iblocks mm file gh /\ gz_ok gh
  /\ fresh_ok gh /\ msg_ok gh /\ out_ok gh /\ s_ain (g_strm gh) < 2 ^ 31 /\ user_src usegs mm sp file gh.
Lemma cinv_u8_mono : forall fl1 fl2 ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 c s m lo file g gh st mm,
  cinv_u8 fl1 ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 c s m lo file g gh st mm ->
  (forall S d, zrd (fl1 (gz_live gh)) mm S d -> zrd (fl2 (gz_live gh)) mm S d) ->
  cinv_u8 fl2 ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 c s m lo file g gh st mm.
Proof using.
  intros fl1 fl2 ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 c s m lo file g gh st mm
         (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) Hf.
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
           (conj (rel_fl_mono fl1 fl2 mm file gh H8 Hf) H9)))))))).
Qed.
Definition cinv_u (fl : bool -> bool) (ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 : word) (c : Cl) (s : St) (m : mem)
    (lo file : Z) (g gh : G) (st : St) (mm : mem) : Prop :=
  ck g gh
  /\ env c st mm (owned dblocks iblocks (Some gh)) (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo
  /\ frame c s st m mm sp []
  /\ (exists j, rw_cells usegs mm (bv_unsigned sp + -80)
                  [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
  /\ file = addr (g_self gh) /\ g_fd gh = g_fd g /\ g_mode gh = GZ_WRITE
  /\ gz_rel usegs addr (fun r => zrd (fl r)) zri d_tin d_tout i_tin i_tout dblocks iblocks mm file gh /\ gz_ok gh
  /\ fresh_ok gh /\ msg_ok gh /\ out_ok gh /\ s_ain (g_strm gh) < 2 ^ 31 /\ user_src usegs mm sp file gh.

Lemma cinv_u_mono : forall fl1 fl2 ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 c s m lo file g gh st mm,
  cinv_u fl1 ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 c s m lo file g gh st mm ->
  (forall S d, zrd (fl1 (gz_live gh)) mm S d -> zrd (fl2 (gz_live gh)) mm S d) ->
  cinv_u fl2 ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 c s m lo file g gh st mm.
Proof using.
  intros fl1 fl2 ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 c s m lo file g gh st mm
         (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) Hf.
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
           (conj (rel_fl_mono fl1 fl2 mm file gh H8 Hf) H9)))))))).
Qed.

(** The loop head's test: the flag (flush <> Z_FINISH) or'ed with (ret = Z_STREAM_END) (UGzComp's). *)
Lemma lor_b2z : forall b c, Z.lor (Z.b2z b) (Z.b2z c) = Z.b2z (b || c).
Proof. intros [|] [|]; reflexivity. Qed.
(** UGzComp's: next_in is not null and next_in + avail_in does not wrap (UBSan's pointer checks after a write). *)
Lemma ni_range_u : forall m (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) -> g_size g <> 0 ->
  s_ain (g_strm g) <> 0 -> 0 < s_ain (g_strm g) -> 0 < ni /\ ni + s_ain (g_strm g) < 2 ^ 63.
Proof using.
  intros m g inp outp nxt start skip ni no how eof past rst ao Hf Hmem Hrng Hsz Ha Ha0.
  destruct Hf as (Hfi & _ & _ & _ & _ & _ & Hfni & _). destruct Hmem as (_ & _ & Huser & _ & _).
  specialize (Hfni Ha). specialize (Huser Ha).
  destruct (s_src (g_strm g)) as [off|bs off].
  - destruct Huser as [Ho Hob]. destruct (Hfi Hsz) as (p & Ep & Einp).
    assert (Hin : In (addr p, addr p + zlen (b_data (g_in g))) (gz_fp addr dblocks iblocks g))
      by (right; apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hsz| exact Ep]).
    rewrite Forall_forall in Hrng. specialize (Hrng _ Hin). cbn [fst snd] in Hrng. lia.
  - destruct Huser as (ua & Eni & _ & _ & Hua & Hub & Ho & Hob). lia.
Qed.

(** The handle relation at another stream relation that agrees at the handle's own stream (    ). *)
Lemma gz_rel_zrd_at : forall (zrd1 zrd2 : bool -> mem -> Z -> DS -> Prop) m A (g : G),
  gz_rel usegs addr zrd1 zri d_tin d_tout i_tin i_tout dblocks iblocks m A g ->
  (forall d, s_z (g_strm g) = ZDef d -> zrd1 (gz_live g) m (A + GZ_OFF_STRM) d ->
             zrd2 (gz_live g) m (A + GZ_OFF_STRM) d) ->
  gz_rel usegs addr zrd2 zri d_tin d_tout i_tin i_tout dblocks iblocks m A g.
Proof.
  intros zrd1 zrd2 m A g H Hf.
  destruct H as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                 p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hfields|]. split; [exact Hmem|].
  split; [| split; assumption].
  unfold gz_zstate in Hz |- *. destruct (s_z (g_strm g)) as [|d|i] eqn:Ez; [exact Hz| |exact Hz].
  destruct Hz as (Hzr & Eti & Eto). split; [first [exact (Hf d Ez Hzr) | exact (Hf d eq_refl Hzr)]| split; assumption].
Qed.

(**       a failed handle's relation ([gzf_e]: the stream at some flag) at one fixed flag, for the walks. *)
Lemma gz_rel_e_weak_fix : forall m A (g : G),
  gz_rel_e usegs addr (fun _ m0 S d => exists b, zrd b m0 S d) zri d_tin d_tout i_tin i_tout dblocks iblocks m A g ->
  exists b : bool, gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => b) r)) zri d_tin d_tout i_tin i_tout dblocks
                     iblocks m A g.
Proof.
  intros m A g H.
  destruct H as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                 p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_zstate in Hz. destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
  - exists true. exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
    split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hfields|]. split; [exact Hmem|].
    split; [| split; assumption]. unfold gz_zstate. rewrite Ez. exact Hz.
  - destruct Hz as ((b & Hzr) & Eti & Eto). exists b.
    exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
    split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hfields|]. split; [exact Hmem|].
    split; [| split; assumption]. unfold gz_zstate. rewrite Ez. exact (conj Hzr (conj Eti Eto)).
  - exists true. exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
    split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hfields|]. split; [exact Hmem|].
    split; [| split; assumption]. unfold gz_zstate. rewrite Ez. exact Hz.
Qed.

(** 1.4: the reset test [if (strm->avail_in == 0 && flush == Z_NO_FLUSH)] is compiled as one [or]. *)
Lemma lor_eq0_nonneg : forall a b, 0 <= a -> 0 <= b -> (Z.lor a b = 0 <-> a = 0 /\ b = 0).
Proof. intros a b _ _. apply Z.lor_eq_0_iff. Qed.

(** gzok26 (        r59): [gz_ok] reads [again], so a store to it keeps [gz_ok] for an int value. *)
Lemma gz_ok_again : forall (g : G) v, gz_ok g -> in_int v -> gz_ok (set_again v g).
Proof.
  intros g v H Hv. unfold gz_ok in *.
  cbn [set_again g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof
       g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm] in *.
  tauto.
Qed.

(** 1.4: the write-out test [flush != Z_FINISH || ret == Z_STREAM_END] is compiled as [snez] / [seqz] and one [or]. *)
Lemma lor_b2z_eq0 : forall b1 b2 : bool, Z.lor (Z.b2z b1) (Z.b2z b2) = 0 <-> b1 = false /\ b2 = false.
Proof.
  intros [|] [|]; cbn; split; intros H;
    first [discriminate H| destruct H as [H1 H2]; discriminate H1| destruct H as [H1 H2]; discriminate H2|
           split; reflexivity| reflexivity].
Qed.

(** [snez (flush - 4)] for a flush in 0..5. *)
Lemma snez_flush4 : forall f, 0 <= f <= 5 -> (0 <? (f mod 18446744073709551616 + -4) mod 18446744073709551616) = negb (f =? 4).
Proof.
  intros f Hf. rewrite (Z.mod_small f) by lia.
  destruct (Z.eq_dec f 4) as [E|E].
  - subst f. reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) E). cbn [negb]. apply Z.ltb_lt.
    destruct (Z_lt_le_dec f 4) as [L|L].
    + rewrite Z.mod_eq by lia. replace ((f + -4) / 18446744073709551616) with (-1); [lia|].
      apply Z.div_unique with (r := f + -4 + 18446744073709551616); lia.
    + rewrite Z.mod_small by lia. lia.
Qed.

Lemma snez_flush4' : forall f, 0 <= f <= 5 ->
  (0 <? (bv_unsigned (gzw f) + -4) mod 18446744073709551616) = negb (f =? 4).
Proof. intros f Hf. rewrite gzw_unsigned. change (2 ^ 64) with 18446744073709551616. apply snez_flush4; exact Hf. Qed.

(** [seqz (ret - 1)] for a return code in int range. *)
Lemma seqz_prev1' : forall p, - 2 ^ 31 <= p < 2 ^ 31 ->
  ((bv_unsigned (gzw p) + -1) mod 18446744073709551616 <? 1) = (p =? 1).
Proof.
  intros p Hp. rewrite gzw_unsigned. change (2 ^ 64) with 18446744073709551616.
  destruct (Z_lt_le_dec p 0) as [N|N].
  - replace (p mod 18446744073709551616) with (p + 18446744073709551616)
      by (apply Z.mod_unique with (q := -1); lia).
    rewrite (Z.mod_small (p + 18446744073709551616 + -1)) by lia.
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. symmetry. apply Z.eqb_neq. lia.
  - rewrite (Z.mod_small p) by lia.
    destruct (Z.eq_dec p 0) as [E|E].
    + subst p. reflexivity.
    + rewrite (Z.mod_small (p + -1)) by lia.
      destruct (Z.eq_dec p 1) as [E1|E1].
      * subst p. reflexivity.
      * rewrite (proj2 (Z.ltb_ge _ _)) by lia. symmetry. apply Z.eqb_neq. exact E1.
Qed.

Lemma lor_b2z_ne0 : forall b1 b2 : bool, Z.lor (Z.b2z b1) (Z.b2z b2) <> 0 -> b1 || b2 = true.
Proof. intros [|] [|] H; try reflexivity. exfalso. apply H. reflexivity. Qed.

(**    's error-arm callees (declared here, after the helper lemmas, so that their `try lia` steps do not see
    these arithmetic facts).  S6, MU: the plain text's [Herrno_r] / [Herrno] are not restated (1.4's error tail
    makes no __errno_location call: it reads errno's cell, [law_errno_at]; GzR/GzWriteApiE.errno_spec_r names the
    PLAIN image's entry).  strerror's keep variant is GzR/GzWriteApiE.strerror_spec_r at MU's entry
    (MgU.GzR.GzReadCallsG.GZC_STRERROR), stated here; [Hstrerr] is its base form, proved as
    GzWriteApiE.strerror_spec_r_base is. *)
Definition strerror_spec_ru : Prop :=
  forall (L : list (Z * Z)) (O : list (ptr * Z)) (Kx : list (Z * Z)) (e : Z),
  0 < e < 4096 ->
  call_contract usegs env frame MgU.GzR.GzReadCallsG.GZC_STRERROR strerror_stack O (gret gops tt) [] Kx (fun _ => O)
    (fun _ s _ _ a0 _ _ _ _ _ _ _ => a0 = Z_to_bv 64 e /\ GzWriteApiE.wr_all wr_refused s L)
    (fun _ s' m' a0' => (exists M, a0' = Z_to_bv 64 M
       /\ cstr usegs m' M (gstrerror gops e) /\ ro_bytes usegs M (gz_bytes (gstrerror gops e ++ [0]))
       /\ zlen (gstrerror gops e) <= 46
       /\ exists sl, ro_bytes usegs (M + zlen (gstrerror gops e) + 1) sl
                     /\ (- (M + zlen (gstrerror gops e) + 1)) mod 8 <= Z.of_nat (length sl)
                     /\ M + zlen (gstrerror gops e) + 1 + Z.of_nat (length sl) <= 2 ^ 64)
                        /\ GzWriteApiE.wr_all wr_refused s' L).
Hypothesis Hstrerr_r : strerror_spec_ru.
Lemma Hstrerr : MgU.GzR.GzReadCallsG.strerror_spec usegs gops strerror_stack env frame.
Proof using Hstrerr_r.
  intros O Kx e He. eapply call_contract_mono; [| eapply GzWriteApiE.call_contract_pre; [| exact (Hstrerr_r [] O Kx e He)]].
  - intros r s' m' a0' Hr. exact (proj1 Hr).
  - intros c s m sp a0 a1 a2 a3 a4 a5 a6 a7 Hp. split; [exact Hp| constructor].
Qed.
(** The two callees' stack room, behind a definition so that the theorem's many `lia` calls do not see it. *)
Definition es_room (a b c : Z) : Prop := 80 + a <= c /\ 80 + b <= c /\ 0 <= a /\ 0 <= b.
Hypothesis Hstk_es : es_room errno_stack strerror_stack (stack_of FGz_comp).
(** 1.4 (            , item B): gz_comp takes errno's cell from __errno_location BEFORE the write and reads errno
    with a plain load after a failed one: UErrno14's fourth law (GzErrno14's third, at [usegs]). *)
Hypothesis law_errno_at : errno_at_lawU env errno_at.

(** [gz_comp_stmtE] at an entry stream flag [b0] (    ,         2026-11-03): [b0 = true] is [gz_comp_stmtE]; otherwise
    a failed handle whose stream a Z_FINISH call finished ([gz_comp_stmtEf]): nothing pending, compressing, no reset
    pending, so the body goes straight into the deflate loop with the live flag [b0]. *)
Lemma gz_comp_okE_gen : forall (bz0 : bool) (g : G) (file flush : Z),
  (bz0 = true \/ (flush = Z_FINISH /\ s_ain (g_strm g) = 0 /\ g_size g <> 0 /\ g_direct g = 0 /\ g_reset g = 0)) ->
  0 <= flush <= Z_BLOCK -> g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> s_ain (g_strm g) < 2 ^ 31 ->
  gz_contract usegs gzio_pc_u stack_of dblocks iblocks env frame FGz_comp (Some g) (gz_comp gops gfuel g flush) []
    (fun r => Some (fst r))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       at_file usegs addr (fun r => zrd (r && bz0)) zri d_tin d_tout i_tin i_tout dblocks iblocks (Some g) file s m a0
       /\ a1 = gzw flush /\ wr_ok s (g_fd g) /\ user_src usegs m sp file g)
    (fun r s' m' a0' =>
       (snd r = 0 -> res_w usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file r s' m' a0')
       /\ (snd r = -1 -> res_w_e usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file r s' m' a0'
                         /\ err_set (g_err (fst r))
                         /\ comp_fin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks flush file r s' m')
       /\ g_seek (fst r) = g_seek g
       /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g
       /\ (snd r = 0 \/ snd r = -1) /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
       /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
       /\ g_direct (fst r) = g_direct g /\ src_keep g (fst r)
       /\ (snd r = -1 -> flush = Z_NO_FLUSH -> g_size g <> 0 -> stale_ok wr_refused s' (fst r)) /\ s_ain (g_strm (fst r)) <= s_ain (g_strm g)
       (* zlib 1.4 (A), erratum a1: a -1 leaves again 0 (the write failures: write_spec_e has no EAGAIN), or no
          buffers (gz_comp's own gz_init failed) *)
       /\ (snd r = -1 -> g_again (fst r) = 0 \/ g_size (fst r) = 0)).
Proof.
  intros bz0 g file flush Hb0 Hfl Hmode Hfresh Hmsgok Houtok Hain31.
  unfold gz_contract, call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv ([Hf Ha0] & Ha1 & Hwr & Huser) Hlo Hsp Hfc.
  subst a0 a1. unfold gzio_pc_u.
  assert (Hfl5 : 0 <= flush <= 5) by (unfold Z_BLOCK in Hfl; lia).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst0. pose proof Hst0 as (Hlo0 & _ & _).
  pose proof (Hstk_nn FGz_init) as Hsi.
  assert (Hspm : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) <= bv_unsigned sp)
    by (rewrite sp_minus by lia; lia).
  pose (CI := cinv_u8 (fun r => r) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 c s m lo file g).
  pose (CL := fun gh st mm => exists bb : bool,
                cinv_u8 (fun r => r && bb) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 c s m lo file g gh st mm
                /\ g_reset gh = 0 /\ (flush <> Z_FINISH -> bb = true) /\ (bb = false -> s_ain (g_strm gh) = 0)).
  pose (Q := gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun r0 : G * Z => owned dblocks iblocks (Some (fst r0)))
               (fun r0 s0' m0' a0' => (snd r0 = 0 -> res_w usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks
                                                       iblocks file r0 s0' m0' a0')
                                      /\ (snd r0 = -1 -> res_w_e usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                                                           file r0 s0' m0' a0'
                                                         /\ err_set (g_err (fst r0))
                                                         /\ comp_fin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks
                                                              iblocks flush file r0 s0' m0')
                                      /\ g_seek (fst r0) = g_seek g
                                      /\ w_back g (fst r0) /\ gz_used (fst r0) = gz_used g
                                      /\ (snd r0 = 0 \/ snd r0 = -1) /\ (g_size g <> 0 -> g_size (fst r0) = g_size g)
                                      /\ x_pos (g_x (fst r0)) = x_pos (g_x g)
                                      /\ (snd r0 = 0 -> s_ain (g_strm (fst r0)) = 0)
                                      /\ g_direct (fst r0) = g_direct g /\ src_keep g (fst r0)
                                      /\ (snd r0 = -1 -> flush = Z_NO_FLUSH -> g_size g <> 0 ->
                                            stale_ok wr_refused s0' (fst r0))
                                      /\ s_ain (g_strm (fst r0)) <= s_ain (g_strm g)
                                      /\ (snd r0 = -1 -> g_again (fst r0) = 0 \/ g_size (fst r0) = 0))).
  (* the epilogue at 0x179a0 (MU): a0 = s1, the saved registers back, the frame popped; s9 stays the caller's *)
  assert (EPI : forall (fl : bool -> bool) gh st mm r (ra' t0' t1' t2' s2' s3' s4' s5' s6' s7' s8' a0' a1' a2' a3'
                                  a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     cinv_u8 fl ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 c s m lo file g gh st mm -> frm0 fc' -> (r = 0 \/ r = -1) ->
     (r = 0 -> s_ain (g_strm gh) = 0) ->
     (r = 0 -> forall m0 S d, zrd (fl (gz_live gh)) m0 S d -> zrd (gz_live gh) m0 S d) ->
     (r = -1 -> err_set (g_err gh)) ->
     (r = -1 -> (forall m0 S d, zrd (fl (gz_live gh)) m0 S d -> zrd (gz_live gh) m0 S d)
                \/ (flush = Z_FINISH /\ s_ain (g_strm gh) = 0)) ->
     (r = -1 -> flush = Z_NO_FLUSH -> g_size g <> 0 -> stale_ok wr_refused st gh) ->
     (r = -1 -> g_again gh = 0 \/ g_size gh = 0) ->
     evt usegs (Q (gh, r) st)
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (Z_to_bv 64 r) a0' a1' a2'
                a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x270)%Z)) fc' None mm (seg_rom usegs))).
  { intros fl gh st mm r ra' t0' t1' t2' s2' s3' s4' s5' s6' s7' s8' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5'
           t6' F' fc' Hci Hfc' Hr Hr0 Hlive Herr0 Hfin0 Hstale0 Hag0.
    destruct Hci as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' & Hain' & Hus').
    do 13 zstep.
    apply evt_done. unfold Q, gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc'|].
    split.
    { cbn [fst]. eapply (Lpop c st mm _ sp (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo s m _ Henv' Henv Hspm).
      rewrite sp_minus by lia. pose proof (stk_of_rw_cells usegs _ _ _ FR') as Hs'. cbn in Hs'.
      change (Z.of_nat 80) with 80 in Hs'.
      replace (bv_unsigned sp + -80 + 80) with (bv_unsigned sp) in Hs' by lia. exact Hs'. }
    split; [exact Hfr'|].
    split; [apply keeps_nil|].
    pose proof Hck' as (Edir & Ep & Es & Ek & Esz & Hsr & Hskp & Hsin & Hswt & Hal).
    pose proof Hf as Hf'. destruct Hf' as [[Hfile _] Hok]. destruct (Hok g eq_refl) as [_ [Hnz Hhi]].
    cbn [fst snd].
    split.
    { intros Er. unfold res_w, res_int. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity|]| split; [exact Hfresh'| split; [exact Hmsg'| exact Houtk']]].
      split.
      + split; [exact Efile|]. eapply rel_fl_mono; [exact Hrel'|]. intros Sq dq Hq. exact (Hlive Er mm Sq dq Hq).
      + intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| exact Hhi]]. }
    split.
    { intros Er. split; [| split; [exact (Herr0 Er)|]].
      - split; [| split; [exact Hfresh'| split; [exact Hmsg'| exact Houtk']]].
        split; [rewrite gzw_wz; reflexivity|].
        split.
        + split; [exact Efile|]. apply GzStale.gz_rel_to_e.
          eapply gz_rel_zrd_mono; [| exact Hrel']. intros bq mq Sq dq Hq. exists (fl bq). exact Hq.
        + intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| exact Hhi]].
      - unfold comp_fin. cbn [fst].
        destruct (Hfin0 Er) as [Hl| [Ef Ea]]; [left| right; split; [exact Ef| exact Ea]].
        split.
        + split; [exact Efile|]. eapply rel_fl_mono; [exact Hrel'|]. intros Sq dq Hq. exact (Hl mm Sq dq Hq).
        + intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| exact Hhi]]. }
    split; [exact Es|].
    unfold w_back.
    split; [split; [rewrite Emode', Hmode; reflexivity| split; [exact Efd| split; [exact Hsr| split; [exact Hsin| exact Hswt]]]]|].
    split; [unfold gz_used; rewrite Ep, Es, Ek; reflexivity|].
    split; [exact Hr| split; [exact Esz| split; [exact Ep| split; [exact Hr0| split; [exact Edir|]]]]].
    split; [exact Hskp| split; [exact Hstale0| split; [exact Hal| exact Hag0]]]. }
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss_all. cbn [owned gz_allocs] in Hss_all.
  pose proof Hss_all as Hssep. cbn [fp_of map] in Hssep.
  apply Forall_inv in Hssep. cbn [fst snd] in Hssep. rewrite <- Hfile in Hssep. unfold GZ_STATE_SIZE in Hssep.
  (* the failed write's common tail at 0x186a8 (1.4): errno is in a0 (the EAGAIN test and again = 1 are done by the
     two entries, 0x17860 and 0x1787c); text = strerror(errno); gz_error(state, Z_ERRNO, text); -1 through the
     epilogue.  [gq] is the handle the model passes to gz_error, at [mq] in the write's state [st1]. *)
  pose (QE := fun (r : G * Z) (st' : St) (ms' : machine_state) => snd r = -1 /\ Q r st' ms').
  assert (ERRC : forall (fl : bool -> bool) gq st1 mq e
                        (ra' t0' t1' t2' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' t3' t4' t5'
                         t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     cinv_u8 fl ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 c s m lo file g gq st1 mq ->
     frm0 fc' -> g_size gq <> 0 -> 0 < e < 4096 ->
     ((forall m0 S d, zrd (fl (gz_live gq)) m0 S d -> zrd (gz_live gq) m0 S d)
      \/ (flush = Z_FINISH /\ s_ain (g_strm gq) = 0)) ->
     (flush = Z_NO_FLUSH -> g_size g <> 0 -> stale_ok wr_refused st1 gq) ->
     g_again gq = 0 ->
     implM usegs (gbind gops (gz_error gops gq Z_ERRNO (Some (gstrerror gops e))) (fun g' => gret gops (g', -1))) st1
       QE
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) s1' (Z_to_bv 64 e) a1' a2'
                a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x258)%Z)) fc' None mq (seg_rom usegs))).
  { intros fl gq st1 mq e ra' t0' t1' t2' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' t3' t4' t5' t6'
           F' fc' Hciq Hfcq Hszq Heq Hfnq Hstq Hagq.
    pose proof Hciq as (Hck' & Henv1 & Hfr01 & FR1 & Efile & Efd & Emode' & Hrel1 & Hok' & Hfresh' & Hmsg' & Houtk' &
                        Hain' & Hus1).
    pose proof Hok' as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    pose proof Hstk_es as (Hse1 & Hse2 & Hse3 & Hse4).
    assert (Hsp16' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) mod 16 = 0).
    { rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp. }
    pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
    (* road (B): the refusal the failed write left ([stale_keys gq], when the handle is stale), kept by the tail's
       two callees (their keep variants) *)
    pose (L := if (flush =? Z_NO_FLUSH) && negb (g_size g =? 0) then GzWriteApiE.stale_keys gq else []).
    assert (HL1 : GzWriteApiE.wr_all wr_refused st1 L).
    { unfold L. destruct (Z.eqb_spec flush Z_NO_FLUSH) as [Efl|Efl]; destruct (Z.eqb_spec (g_size g) 0) as [Esz|Esz];
        cbn [andb negb];
        [constructor| exact (GzWriteApiE.stale_ok_keys wr_refused st1 gq (Hstq Efl Esz))| constructor| constructor]. }
    (* strerror(errno): the model's step is [ret tt] *)
    unfold implM. apply impl_from_evt.
    zstep. ileave.
    lazymatch goal with
    | |- implM ?sg ?G0 ?sq ?Qq ?msq => refine (implM_pure tt (fun _ => G0) sq Qq msq _)
    end.
    rewrite <- (gret_mret _ tt).
    eapply implM_bind.
    { eapply (Hstrerr_r L (owned dblocks iblocks (Some gq)) (fp_of addr (owned dblocks iblocks (Some gq))) e Heq);
        [exact Henv1| | rewrite sp_minus by lia; lia| exact Hsp16'| exact Hfcq].
      cbv beta. split; [| exact HL1].
      first [reflexivity | (rewrite ?sx32_wz by lia; reflexivity) | (f_equal; lia)]. }
    intros [] st6 ms6 Hp6.
    destruct Hp6 as (q0 & q1 & q2 & c0q & c1q & c2q & c3q & c4q & c5q & c6q & c7q & q3 & q4 & q5 & q6 & F6 & fc6 & m6 &
                     Ems6 & Hfc6 & Henv6 & Hfr6 & Hk6 & ((Mq & EM & HMc & HMro & HMl & HMs) & HL6)).
    subst ms6 c0q. cbv beta.
    lazymatch goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity) end.
    pose proof (Lmi _ _ _ _ _ _ _ Henv6) as Hmi6.
    (* the handle at [m6]: strerror kept everything it owns *)
    assert (Habove6 : forall x : word, bv_unsigned sp <= bv_unsigned x -> m6 x = mq x).
    { intros x Hx. apply (Labove _ _ _ _ _ _ _ x Hfr6); [rewrite sp_minus by lia; lia| exact I]. }
    assert (Hrel6 : gz_rel usegs addr (fun r => zrd (fl r)) zri d_tin d_tout i_tin i_tout dblocks iblocks m6 file gq).
    { rewrite Efile. apply (gz_rel_keep mq m6 gq); [rewrite <- Efile; exact Hrel1| lia| exact Hk6|].
      rewrite <- Efile. exact (user_keep_premise mq m6 sp file gq Hus1 Habove6). }
    assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gq))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    pose proof (user_src_agree mq m6 sp file gq Hus1
                  ltac:(eapply keeps_agree_iv; [exact Hk6| exact Hin_b| unfold GZ_OFF_STRM; lia| unfold GZ_OFF_STRM; lia]))
      as Hus6.
    pose proof Hrel6 as Hrel6'.
    destruct Hrel6' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    pose proof Hmem as (_ & _ & _ & Hpm & _).
    assert (Hpin : In (fst (g_path gq), zlen (snd (g_path gq)) + 1) (err_rest_g gq)).
    { unfold err_rest_g. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
    pose proof (owned_err_perm_g gq Hszq) as HOperm.
    pose proof (err_rest_g_sep gq Hszq Hdisj) as HOsep.
    (* mv a2, a0; li a1, -1; li s2, -1; mv a0, s0; gz_error(state, Z_ERRNO, text) *)
    unfold implM. apply impl_from_evt.
    zstep. zstep. zstep. zstep. zstep. ileave.
    rewrite gbind_mbind.
    eapply implM_bind.
    { eapply (Hgzerr_r L gq Z_ERRNO (Some (gstrerror gops e)) Mq (err_rest_g gq) nxt inp outp start skip how eof past rst
                pad0 pad1).
      - unfold in_int, Z_ERRNO. lia.
      - exact Her2'.
      - rewrite <- Efile. lia.
      - rewrite <- Efile. unfold GZ_STATE_SIZE. lia.
      - exact Hpl'.
      - exact Hpin.
      - exact HOsep.
      - exact Hmsg'.
      - intros p bs Em. eapply msg_addr_pos; [exact Hrng| exact Em].
      - eapply Lperm; [exact HOperm| exact Henv6].
      - cbv beta. split; [| exact HL6].
        split; [rewrite <- Efile; exact Hhead|].
        split; [split; [exact (proj1 Hpm)| exact Hpt']|].
        split; [first [(rewrite <- Efile; reflexivity) | (f_equal; lia)]|].
        split; [rewrite gzw_wz; first [reflexivity | (unfold Z_ERRNO; f_equal; lia)]|].
        split; [exact HMc|]. split; [exact HMro|]. split; [exact HMl|].
        split; [first [reflexivity | (f_equal; lia)]|].
        intros _. exact HMs.
      - rewrite sp_minus by lia. lia.
      - exact Hsp16'.
      - exact Hfc6. }
    intros g' st8 ms8 Hp8.
    destruct Hp8 as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F8 & fc8 & m8 & Ems8 &
                     Hfc8 & Henv8 & Hfr8 & Hk8 & ((Her8 & Hmok8 & Hhead8 & Hmsg8) & HL8)).
    subst ms8. cbv beta.
    lazymatch goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity) end.
    rewrite gret_mret. apply implM_ret.
    pose proof Her8 as (h' & e' & mg' & Eg' & He' & Hh').
    (* the refusal, kept to [st8] *)
    assert (Hst8 : flush = Z_NO_FLUSH -> g_size g <> 0 -> stale_ok wr_refused st8 gq).
    { intros Hfl0 Hsz0. apply (GzWriteApiE.stale_ok_keys_back wr_refused st1 st8 gq (Hstq Hfl0 Hsz0)).
      unfold L in HL8. rewrite (proj2 (Z.eqb_eq _ _) Hfl0), (proj2 (Z.eqb_neq _ _) Hsz0) in HL8. exact HL8. }
    (* the handle gz_error left, at [m8] *)
    assert (Hab8 : forall x : word, bv_unsigned sp <= bv_unsigned x -> m8 x = m6 x).
    { intros x Hx. apply (Labove _ _ _ _ _ _ _ x Hfr8); [rewrite sp_minus by lia; lia| exact I]. }
    assert (Hus_ag : forall bs off, s_src (g_strm gq) = SrcUser bs off -> s_ain (g_strm gq) <> 0 ->
              forall ua, ni = ua + off -> 0 < ua -> agree_on m6 m8 ua (zlen bs)).
    { intros bs off Esrc Haq ua Eni Hua.
      pose proof Hmem as (_ & _ & Husr & _ & _). specialize (Husr Haq). rewrite Esrc in Husr.
      destruct Husr as (ua0 & Eni0 & _ & _ & Hua0 & Hub0 & Ho0 & Hob0).
      apply (user_keep_premise m6 m8 sp file gq Hus6 Hab8 bs off ua Esrc Haq Hua); [lia|].
      rewrite <- Eni. exact (rw_cells_prefix usegs _ _ [C8 (Z_to_bv 64 ni)] _ Hzs). }
    assert (Hulo : forall bs0 off0, s_src (g_strm gq) = SrcUser bs0 off0 -> s_ain (g_strm gq) <> 0 ->
              forall ua, ni = ua + off0 -> forall p bs, g_msg g' = Some (p, bs) -> addr p + zlen bs + 1 <= ua).
    { intros bs0 off0 Esrc Haq ua Eni p bs Em.
      pose proof Hmem as (_ & _ & Husr & _ & _). specialize (Husr Haq). rewrite Esrc in Husr.
      destruct Husr as (ua0 & Eni0 & _ & _ & Hua0 & Hub0 & Ho0 & Hob0).
      assert (Eua : ua = ua0) by lia. subst ua0.
      assert (Hspu : bv_unsigned sp <= ua).
      { apply (Hus6 bs0 off0 ua Esrc Haq Hua0); [lia|].
        pose proof (rw_cells_bytes_at usegs _ _ _ (rw_cells_prefix usegs _ _ [C8 (Z_to_bv 64 ni)] _ Hzs)) as Hb.
        cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. rewrite Eni in Hb. exact Hb. }
      pose proof (Hheap _ _ _ _ _ _ _ Henv8) as Hb8. rewrite Forall_forall in Hb8.
      assert (Hin : In (p, zlen bs + 1) ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ err_rest_g gq)).
      { right. apply in_or_app. left. unfold msg_allocs. rewrite Em. left. reflexivity. }
      specialize (Hb8 _ (in_fp addr _ _ Hin)). cbn [fst snd] in Hb8.
      pose proof (Hstk_nn FGz_comp) as Hsc. lia. }
    assert (Hrel8 : gz_rel usegs addr (fun r => zrd (fl r)) zri d_tin d_tout i_tin i_tout dblocks iblocks m8 file g').
    { rewrite Efile.
      apply (rel_err_gen m6 m8 gq g' Z_ERRNO nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2).
      - exact Hszq.
      - exact Emode'.
      - rewrite <- Efile. exact Hzs.
      - exact Hfields.
      - exact Hmem.
      - rewrite <- Efile. exact Hz.
      - exact Hdisj.
      - exact Hrng.
      - exact Hk8.
      - exact Hus_ag.
      - exact Her8.
      - exact Hulo.
      - exact Hhead8.
      - exact Hmsg8. }
    assert (Hag8 : agree_on m6 m8 (file + GZ_OFF_STRM) 8).
    { eapply keeps_agree_iv; [exact Hk8| left; reflexivity| cbn [fst snd]; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia
                             | cbn [fst snd]; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia]. }
    assert (FR8 : rw_cells usegs m8 (bv_unsigned sp + -80)
                    [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs mq m8 _ _ FR1). intros x Hx. cbn in Hx.
      transitivity (m6 x).
      - apply (Labove _ _ _ _ _ _ _ x Hfr8); [rewrite sp_minus by lia; lia| exact I].
      - apply (Labove _ _ _ _ _ _ _ x Hfr6); [rewrite sp_minus by lia; lia| exact I]. }
    assert (Hci8 : cinv_u8 fl ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 c s m lo file g g' st8 m8).
    { split; [rewrite Eg'; apply (ck_same g gq); [exact Hck'| reflexivity ..]|].
      split.
      { eapply Lperm; [| exact Henv8]. apply Permutation_sym. rewrite Eg'.
        exact (owned_err_perm_g (set_msg mg' (set_err e' (set_have h' gq))) Hszq). }
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr01 (Ltrans _ _ _ _ _ _ _ _ _
                       (Lmono _ _ _ _ _ _ _ [] [] Hfr6 Hspm (fun x H => H))
                       (Lmono _ _ _ _ _ _ _ [] [] Hfr8 Hspm (fun x H => H))))|].
      split; [exact FR8|].
      split; [rewrite Eg'; exact Efile|]. split; [rewrite Eg'; exact Efd|]. split; [rewrite Eg'; exact Emode'|].
      split; [exact Hrel8|].
      split; [exact (gz_ok_err gq g' Z_ERRNO Hok' Her8 ltac:(unfold in_int, Z_ERRNO; lia))|].
      split; [rewrite Eg'; exact Hfresh'|]. split; [exact Hmok8|]. split; [rewrite Eg'; exact Houtk'|].
      split; [rewrite Eg'; exact Hain'|].
      rewrite Eg'. exact (user_src_agree m6 m8 sp file gq Hus6 Hag8). }
    assert (Herr8 : err_set (g_err g')).
    { rewrite Eg'. change (err_set e'). unfold err_set.
      destruct He' as [-> | ->]; unfold Z_ERRNO, Z_MEM_ERROR, Z_OK, Z_BUF_ERROR; split; lia. }
    eapply evt_mono.
    { apply (EPI fl g' st8 m8 (-1)); [exact Hci8| exact Hfc8| right; reflexivity| intros C; discriminate C
                                    | intros C; discriminate C| intros _; exact Herr8
                                    | intros _; rewrite Eg'; exact Hfnq
                                    | intros _ Hfl0 Hsz0; rewrite Eg'; exact (Hst8 Hfl0 Hsz0)
                                    | intros _; left; rewrite Eg'; exact Hagq]. }
    intros msq HQ. unfold QE. split; [reflexivity| exact HQ]. }
  unfold gz_comp.
  match goal with |- implM _ (gbind gops _ ?k) _ _ _ => set (K := k) end.
  assert (DIRL : forall n gh st mm (ra' t0' t1' t2' a0' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' a1v : word)
                        (F' : bvmap 5 word) (fc' : bv 32),
     CI gh st mm -> frm0 fc' -> g_size gh <> 0 -> g_direct gh <> 0 -> s_ain (g_strm gh) <> 0 ->
     bytes_at usegs mm (file + 136) (le8 a1v) ->
     implM usegs (gz_direct_loop gops n gh) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file)
                (Z_to_bv 64 (file + 136)) a0' a1v a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (bv_unsigned tp + -164))
                (Z_to_bv 64 2147483647) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x88)%Z)) fc' None mm (seg_rom usegs))).
  { induction n as [|n IH]; intros gh st mm ra' t0' t1' t2' a0' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' a1v F' fc'
           Hci Hfc' Hsz Hdn Ha Ha1.
    { cbn [gz_direct_loop]. rewrite gunr_munr. apply implM_unr. }
    pose proof Hci as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' & Hain' & Hus').
    pose proof Hok' as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    unfold in_int in Hmd', Hfd', Hdir', Hhw', Heo', Hpa', Hlv', Hstr', Hrs', Hsk2', Her2'.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold GZ_OFF_STRM, zs_head in Hzs.
    assert (Ea1 : a1v = Z_to_bv 64 ni).
    { apply (le8_bytes_unique mm (file + 136)); [exact Ha1|].
      pose proof (rw_cells_bytes_at usegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
      apply bytes_at_app in Hb. exact (proj1 Hb). }
    subst a1v.
    destruct (law_errno_cell _ _ _ _ _ _ _ Henv') as ([ev ER] & TP1 & TP2 & TPO).
    cbn [gz_direct_loop]. rewrite (proj2 (Z.eqb_neq _ _) Ha). cbv zeta.
    rewrite (in_read_long gops _ (set_again 0 gh) _ (GzStale.gz_mem_long usegs addr dblocks iblocks mm gh inp outp ni Hmem)).
    cbv beta. rewrite gbind_mbind.
    unfold implM. apply impl_from_evt.
    assert (Hin_b0 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    pose proof (proj1 (Forall_forall _ _) TPO _ Hin_b0) as TP3. cbn [fst snd] in TP3.
    change (fp_of addr (owned dblocks iblocks (Some gh))) with (gz_fp addr dblocks iblocks gh) in TPO.
    pose proof (munch_refl [(bv_unsigned tp + -164, bv_unsigned tp + -160)] mm) as MU1.
    pose proof (wmono_refl usegs mm) as WM1.
    pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi'.
    clear Hhead Hzs.
    assert (HSe : store_ok usegs mm (Z_to_bv 64 (bv_unsigned tp + -164)) 4 = true) by (apply (rw_cells_store_ok_at usegs mm (bv_unsigned tp + -164) [C4 ev] 0 (C4 ev) 4); [exact ER| reflexivity| reflexivity| unfold wa; cbn [Z.of_nat]; rewrite Z.add_0_r; reflexivity]).
    zstep.


    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => first [rename mx into me | set (me := mx)] end.
    pose proof (bv_unsigned_in_range 64 tp) as TPR. unfold bv_modulus in TPR. change (2 ^ Z.of_N 64) with 18446744073709551616 in TPR.
    assert (MEe : me = write_to_mem mm (wa (bv_unsigned tp + -164 + Z.of_nat 0)) (cbytes (C4 (Z_to_bv 64 0)))).
    { unfold me, wa. cbn [Z.of_nat cbytes]. rewrite Z.add_0_r. reflexivity. }
    pose proof (rw_cells_write usegs mm (bv_unsigned tp + -164) [C4 ev] 0 (C4 ev) (C4 (Z_to_bv 64 0)) ER eq_refl eq_refl ltac:(cbn; trivial)) as ER2.
    rewrite <- MEe in ER2. cbn [cell_upd] in ER2.
    clear MU1 WM1.
    assert (MU1 : munch [(bv_unsigned tp + -164, bv_unsigned tp + -160)] mm me).
    { rewrite MEe. apply munch_write; [apply munch_refl| lia| cbn [cbytes]; rewrite length_le4; change (Z.of_nat 4) with 4; change (2 ^ 64) with 18446744073709551616; lia| ].
      cbn [cbytes]; rewrite length_le4; change (Z.of_nat 4) with 4. unfold inside. cbn. lia. }
    assert (WM1 : wmono usegs mm me) by (rewrite MEe; apply wmono_write; apply wmono_refl).
    assert (Hmi2 : mem_inv usegs me) by (rewrite MEe; apply mem_inv_store_cbytes; [exact Hmi'| cbn; trivial| ]; cbn [csize]; unfold wa; change (Z.of_nat 0) with 0; rewrite Z.add_0_r; exact HSe).
    destruct (law_errno c st mm me (owned dblocks iblocks (Some gh)) (Z_to_bv 64 (bv_unsigned sp + -80))
                (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv' ltac:(rewrite sp_minus by lia; lia)) as [Henve Fre].
    { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & Hx2 & _).
      split; [exact Hx2| exact I]. }
    { exact WM1. }
    { exact Hmi2. }
    { exists (Z_to_bv 64 0). exact ER2. }
    assert (FRn : rw_cells usegs me (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs mm me _ _ FR'). intros x Hx. cbn in Hx.
      first [apply (Labove _ _ _ _ _ _ _ x Fre) | symmetry; apply (Labove _ _ _ _ _ _ _ x Fre)]; [rewrite sp_minus by lia; lia| exact I]. }
    clear FR'. rename FRn into FR'.
    assert (Habovee : forall x : word, bv_unsigned sp <= bv_unsigned x -> me x = mm x).
    { intros x Hx. first [apply (MU1 x) | symmetry; apply (MU1 x)]. cbn. split; [lia| exact I]. }
    assert (Hrele : gz_rel usegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks me file gh).
    { rewrite Efile. apply (gz_rel_keep mm me gh); [rewrite <- Efile; exact Hrel'| lia| |].
      - eapply disj_all_keeps; [exact MU1| exact WM1|]. refine (Forall_impl _ _ TPO).
        intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I].
      - rewrite <- Efile. exact (user_keep_premise mm me sp file gh Hus' Habovee). }
    pose proof (user_src_agree mm me sp file gh Hus' ltac:(intros x Hx; first [apply (MU1 x) | symmetry; apply (MU1 x)];
                  cbn; unfold GZ_OFF_STRM in Hx; split; [lia| exact I])) as Huse.
    clear Hfields Hmem Hz Hdisj Hrng.
    clear nxt inp outp start skip no ti to how eof past rst ao pad0 pad1 p1 p2.
    pose proof Hrele as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni' & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead0 & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    pose proof Hhead0 as Hhead. unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    assert (Ewz : Z_to_bv 64 ni' = Z_to_bv 64 ni).
    { pose proof (rw_cells_bytes_at usegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
      apply bytes_at_app in Hb. destruct Hb as [Hb _].
      assert (Hbq0 : bytes_at usegs me (file + 136) (le8 (Z_to_bv 64 ni))).
      { first [exact Ha1|
               eapply bytes_at_agree; [exact Ha1|]; intros x Hx; first [apply (MU1 x) | symmetry; apply (MU1 x)];
               cbn; rewrite length_le8 in Hx; destruct TP3 as [T|T]; split; [lia| exact I| lia| exact I]]. }
      exact (le8_bytes_unique me (file + 136) _ _ Hb Hbq0). }
    rewrite <- Ewz. clear Ewz Ha1 ni.
    rename ni' into ni.
    assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead0).
    assert (L12 : (12 <= length (pad0_14 gh pad0))%nat) by (eapply gz_head_pad0_len; exact Hhead0).
    clear MU1 WM1 Hhead0.
    pose proof (munch_refl [(file + 76, file + 80)] me) as MU2.
    pose proof (wmono_refl usegs me) as WM2.
    pose proof (Lmi _ _ _ _ _ _ _ Henve) as Hmie.
    zstep. zstep. zstep. rewrite ?sx32_wz by lia.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into ma end.
    set (ga := set_again 0 gh).
    assert (Hrela : gz_rel usegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks ma file ga).
    { unfold ga. rewrite Efile.
      apply (rel_again 0 me ma gh nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 L16 L12);
        rewrite <- ?Efile; assumption. }
    assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    destruct (Lown c st me ma _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henve) as [Henva Hfa].
    { eapply munch_weaken; [| exact MU2]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
    { exact WM2. }
    { exact Hmie. }
    pose proof (user_src_agree me ma sp file gh Huse ltac:(intros x Hx; first [apply (MU2 x) | symmetry; apply (MU2 x)];
                  cbn; unfold GZ_OFF_STRM in Hx; split; [lia| exact I])) as Husa.
    assert (Hfra : frame c s st m ma sp []).
    { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Ltrans _ _ _ _ _ _ _ _ _
               (Lmono _ _ _ _ _ _ _ [] [] Fre Hspm (fun x H => H))
               (Lmono _ _ _ _ _ _ _ [] [] Hfa Hspm (fun x H => H)))). }
    change (owned dblocks iblocks (Some gh)) with (owned dblocks iblocks (Some ga)) in Henva.
    clear MU2 WM2.
    pose proof (avail_bytes me gh inp outp ni nxt start skip no how eof past rst ao Hfields Hmem Hsz Ha ltac:(lia))
      as Hav.
    pose proof (in_avail_len me gh inp outp ni Hmem Ha ltac:(lia)) as Hlav.
    match goal with |- evt _ ?P _ => set (PW := P) end.
    assert (WR : forall a2v, a2v = Z_to_bv 64 (s_ain (g_strm gh) `min` GZ_MAXPUT) ->
                 evt usegs PW
                   (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file)
                            (Z_to_bv 64 (file + 136)) (Z_to_bv 64 1073741824) (Z_to_bv 64 ni) a2v a3' a4' a5'
                            a6' a7' (Z_to_bv 64 (bv_unsigned tp + -164)) (Z_to_bv 64 2147483647) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                       F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0xa0)%Z)) fc' None ma (seg_rom usegs))).
    { intros a2v Ea2. subst a2v. subst PW.
      pose proof Hrela as Hrela'.
      destruct Hrela' as (nxta & inpa & outpa & starta & skipa & nia & noa & tia & toa & howa & eofa & pasta & rsta & aoa &
                          pad0a & pad1a & p1a & p2a & Hhead_a & Hzs_a & Hfields_a & Hmem_a & Hz_a & Hdisj_a & Hrng_a).
      unfold GZ_OFF_STRM, zs_head in Hzs_a.
      assert (Enia : Z_to_bv 64 nia = Z_to_bv 64 ni).
      { pose proof (rw_cells_bytes_at usegs _ _ _ Hzs_a) as Hb. cbn [cells_bytes cbytes] in Hb.
        apply bytes_at_app in Hb. destruct Hb as [Hb _].
        pose proof (rw_cells_bytes_at usegs _ _ _ Hzs) as Hbq0. cbn [cells_bytes cbytes] in Hbq0.
        apply bytes_at_app in Hbq0. destruct Hbq0 as [Hbq0 _].
        exact (le8_bytes_unique ma (file + 136) _ _ Hb Hbq0). }
      rewrite <- Enia.
      zstep. rewrite sx32_wz by lia. zstep.
      ileave. eapply implM_bind.
      { eapply (Hwrite (owned dblocks iblocks (Some ga)) (g_fd ga) nia
                  (firstn (Z.to_nat (s_ain (g_strm gh) `min` GZ_MAXPUT)) (in_avail ga))).
        - unfold in_int, ga. cbn [set_again g_fd]. lia.
        - unfold zlen. rewrite length_firstn. unfold GZ_MAXPUT. lia.
        - exact Henva.
        - split; [change (g_fd ga) with (g_fd gh); rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfra Hwr)|].
          split; [apply bytes_at_firstn;
                  exact (avail_bytes ma ga inpa outpa nia nxta starta skipa noa howa eofa pasta rsta aoa Hfields_a Hmem_a
                           Hsz Ha ltac:(unfold ga; cbn [set_again g_strm]; lia))|].
          split; [rewrite gzw_wz; reflexivity|]. split; [reflexivity|].
          assert (Hput0 : zlen (firstn (Z.to_nat (s_ain (g_strm gh) `min` GZ_MAXPUT)) (in_avail ga))
                          = s_ain (g_strm gh) `min` GZ_MAXPUT)
            by (unfold zlen in *; rewrite length_firstn; change (in_avail ga) with (in_avail gh); unfold GZ_MAXPUT; lia).
          rewrite Hput0. split; [reflexivity|].
          apply (write_place_in ma ga inpa outpa nxta starta skipa nia noa howa eofa pasta rsta aoa sp _ file
                   (s_ain (g_strm gh) `min` GZ_MAXPUT) Hsz Hfields_a Hmem_a Ha
                   ltac:(unfold ga; cbn [set_again g_strm]; unfold GZ_MAXPUT; lia) Husa).
          + pose proof (rw_cells_bytes_at usegs _ _ _ Hzs_a) as Hb. cbn [cells_bytes cbytes] in Hb.
            apply bytes_at_app in Hb. exact (proj1 Hb).
          + rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc'. }
      intros r st1 ms1 Hpost1.
      destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                          F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
      subst ms1.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0xa8)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0xa8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
      set (put := zlen (firstn (Z.to_nat (s_ain (g_strm gh) `min` GZ_MAXPUT)) (in_avail ga))).
      assert (Eput : put = s_ain (g_strm gh) `min` GZ_MAXPUT).
      { subst put. unfold zlen in *. rewrite length_firstn. change (in_avail ga) with (in_avail gh). unfold GZ_MAXPUT. lia. }
      assert (Habove1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> m1 x = ma x).
      { intros x Hx. apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      assert (Hrel1 : gz_rel usegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks m1 file ga).
      { rewrite Efile. change (addr (g_self gh)) with (addr (g_self ga)).
        apply (gz_rel_keep ma m1 ga);
          [change (addr (g_self ga)) with (addr (g_self gh)); rewrite <- Efile; exact Hrela|
           unfold ga; cbn [set_again g_strm]; lia| exact Hkp1|].
        change (addr (g_self ga)) with (addr (g_self gh)). rewrite <- Efile.
        exact (user_keep_premise ma m1 sp file ga Husa Habove1). }
      assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -80)
                      [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree usegs ma m1 _ _ FR'). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      assert (Hblk1 : agree_on ma m1 file 248).
      { eapply keeps_agree_iv; [exact Hkp1| left; reflexivity|
          cbn [fst snd]; change (addr (g_self ga)) with (addr (g_self gh)); rewrite <- Efile; lia|
          cbn [fst snd]; change (addr (g_self ga)) with (addr (g_self gh)); rewrite <- Efile; unfold GZ_STATE_SIZE; lia]. }
      pose proof (user_src_agree ma m1 sp file ga Husa ltac:(intros x Hx; apply Hblk1; unfold GZ_OFF_STRM in Hx; lia))
        as Hus1.
      assert (Hci1 : cinv_u8 (fun r => r) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 c s m lo file g ga st1 m1).
      { split; [apply (ck_same g gh); [exact Hck'| reflexivity ..]|].
        split; [exact Henv1|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfra (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)))|].
        split; [exact FR1|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel1|]. split; [apply gz_ok_again; [exact Hok'| unfold in_int; lia]|].
        split; [exact Hfresh'|]. split; [exact Hmsg'|]. split; [exact Houtk'|]. split; [exact Hain'|].
        exact Hus1. }
      clear Hhead Hzs FR' Hhead_a Hzs_a.
      destruct r as [k|e]; cbv iota in HR1.
      2: { (* the write failed (0x18690): errno, then the tail [ERRC]; 1.4 (A): write_spec_e's errno is not EAGAIN,
              so again stays 0 *)
           destruct HR1 as (Heq & Ea0 & Henoq & Hwref & Hnag). subst e0. cbv beta iota.
           pose proof (law_errno_at _ _ _ _ _ _ _ _ Henv1 Henoq) as ERv. change Usegs.usegs with usegs in ERv.
           unfold implM. apply impl_from_evt.
           zstep. zstep. first [if_lit | idtac].
           zstep. rewrite ?sx32_wz by lia. zstep. zstep. brf Kb.
           - (* not EAGAIN: errno stays in a0 *)
             assert (Hne : e <> 11) by (intros E; apply Kb; rewrite E; reflexivity).
             assert (Hbl : blocked e = false) by (unfold blocked, EAGAIN; apply Z.eqb_neq; exact Hne).
             ileave. rewrite Hbl.
             assert (Ega : set_again 0 ga = ga) by reflexivity. rewrite Ega.
             eapply implM_mono.
             { apply (ERRC (fun r => r) ga st1 m1 e).
               - exact Hci1.
               - exact Hfc1.
               - exact Hsz.
               - exact Heq.
               - left; intros ? ? ? Hq; exact Hq.
               - intros _ _. split; [intros Ed; exfalso; exact (Hdn Ed)|].
                 intros _. rewrite <- (Eput : put = Z.min (s_ain (g_strm ga)) GZ_MAXPUT). exact Hwref.
               - reflexivity. }
             intros rq stq msq HQ. destruct HQ as [_ HQ]. exact HQ.
           - (* EAGAIN: excluded by write_spec_e (1.4 (A)) *)
             assert (E11 : e = 11)
               by (first [exact Kb| apply (mod64_int_eq_l _ 11 Kb); lia|
                          rewrite ?unsigned_lit_wrap in Kb; apply (mod64_int_eq_l _ 11 Kb); lia]).
             exfalso. apply Hnag. rewrite E11. reflexivity. }
      destruct HR1 as (_ & Hk & ->).
      assert (Hput : 0 <= put <= GZ_MAXPUT) by (rewrite Eput; unfold GZ_MAXPUT; lia).
      assert (Hkb : 0 <= k <= GZ_MAXPUT /\ k <= s_ain (g_strm gh)).
      { destruct Hk as [Hk0 Hk1]. unfold zlen in Hk1. rewrite length_firstn in Hk1. unfold GZ_MAXPUT in *. lia. }
      pose proof Hrel1 as Hrel1'.
      destruct Hrel1' as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 &
                          ao1 & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
      unfold gz_head in Hhead1. unfold GZ_OFF_STRM, zs_head in Hzs1.
      cbv beta iota.
      pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
      pose proof (munch_refl [(file + 136, file + 148)] m1) as MUs. pose proof (wmono_refl usegs m1) as WMs.
      pose proof (keep_intro _ Hzs1) as Kzs1.
      pose proof (ni_range_u me gh inp outp nxt start skip ni no how eof past rst ao Hfields Hmem Hrng Hsz Ha
                    ltac:(lia)) as Hnir.
      pose proof (ni_range_u m1 gh inp1 outp1 nxt1 start1 skip1 ni1 no1 how1 eof1 past1 rst1 ao1 Hfields1 Hmem1 Hrng1
                    Hsz Ha ltac:(lia)) as Hnir1.
      unfold implM. apply impl_from_evt.
      zstep. rewrite (swrap32_small' k) by (unfold GZ_MAXPUT in Hkb; lia).
      zstep. br Kn.
      zstep. rewrite ?sx32_wz by (unfold ga; cbn [set_again g_strm]; lia). zstep. zstep. zstep.
      rewrite ?(land_31 k) by (unfold GZ_MAXPUT in Hkb; lia).
      zstep. zstep. zstep. br_trap. do 4 zstep. br_trap. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m2 end.
      try rewrite (land_31 k) in * by (unfold GZ_MAXPUT in Hkb; lia).
      try rewrite (swrap32_id (s_ain (g_strm gh) - k)) in * by (unfold GZ_MAXPUT in Hkb; lia).
      try rewrite (swrap32_id (s_ain (g_strm ga) - k)) in * by (unfold ga; cbn [set_again g_strm]; unfold GZ_MAXPUT in Hkb; lia).
      rewrite (Z.mod_small (s_ain (g_strm ga))) in * by (unfold ga; cbn [set_again g_strm]; lia).
      try rewrite (swrap32_id (s_ain (g_strm ga) - k)) in * by (unfold ga; cbn [set_again g_strm]; unfold GZ_MAXPUT in *; lia).
      rewrite ?(Z.add_comm k ni1) in *.
      (* the handle is [in_advance k ga] now *)
      assert (Hin_b1 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some ga))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
      destruct (Lown c st1 m1 m2 _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv1) as [Henv2 Hf2].
      { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b1 Hx). lia. }
      { exact WMs. }
      { exact Hmi1. }
      assert (Hrel2 : gz_rel usegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file
                        (in_advance k ga)).
      { rewrite Efile. change (addr (g_self gh)) with (addr (g_self ga)).
        apply (rel_in_advance m1 m2 ga k nxt1 inp1 outp1 start1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1
                 pad01 pad11 p11 p21).
        - change (addr (g_self ga)) with (addr (g_self gh)). rewrite <- Efile. exact Hhead1.
        - exact Hfields1.
        - exact Hmem1.
        - change (addr (g_self ga)) with (addr (g_self gh)). rewrite <- Efile. exact Hz1.
        - exact Hdisj1.
        - exact Hrng1.
        - change (addr (g_self ga)) with (addr (g_self gh)). rewrite <- Efile. exact MUs.
        - exact WMs.
        - change (addr (g_self ga)) with (addr (g_self gh)). rewrite <- Efile. exact Hzs1.
        - unfold ga. cbn [set_again g_strm]. lia. }
      assert (Hci2 : CI (in_advance k ga) st1 m2).
      { split; [apply ck_adv; [apply (ck_same g gh); [exact Hck'| reflexivity ..]| unfold ga; cbn [set_again g_strm]; lia]|].
        split; [rewrite owned_advance; exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfra (Ltrans _ _ _ _ _ _ _ _ _
                         (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))
                         (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))))|].
        split; [exact FR1|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel2|]. split; [apply gz_ok_advance; [apply gz_ok_again; [exact Hok'| unfold in_int; lia]| unfold ga; cbn [set_again g_strm]; lia]|].
        split; [split; [intros Hs0; exfalso; exact (Hsz Hs0)| intros Hdd; first [exfalso; apply Hdd; assumption | match goal with H : fresh_ok _ |- _ => exact (proj2 H Hdd) end]]|]. split; [exact Hmsg'|]. split; [unfold out_ok, comp_live; intros (_ & _ & Hdz); exfalso; exact (Hdn Hdz)|].
        split; [cbn; lia|].
        apply (user_src_advance m1 m2 sp file ga inp1 outp1 ni1 k Hus1 Hmem1).
        - unfold keep in Kzs1. pose proof (rw_cells_bytes_at usegs _ _ _ Kzs1) as Hb. cbn [cells_bytes cbytes] in Hb.
          apply bytes_at_app in Hb. exact (proj1 Hb).
        - pose proof (rw_cells_bytes_at usegs _ _ _ Hzs1) as Hb. cbn [cells_bytes cbytes] in Hb.
          apply bytes_at_app in Hb. exact (proj1 Hb).
        - unfold ga; cbn [set_again g_strm]; lia. }
      rewrite ?sx32_wz by (unfold ga; cbn [set_again g_strm]; lia).
      brf K2.
      +
        try rewrite (Z.mod_small (s_ain (g_strm ga))) in K2 by (unfold ga; cbn [set_again g_strm]; lia).
        assert (Hgt : s_ain (g_strm (in_advance k ga)) <> 0).
        { cbn [in_advance set_ain set_src set_strm g_strm s_ain]. lia. }
        ileave. eapply IH; [exact Hci2| exact Hfc1| exact Hsz| exact Hdn| exact Hgt|].
        pose proof (rw_cells_bytes_at usegs _ _ _ Hzs1) as Hb. cbn [cells_bytes cbytes] in Hb.
        apply bytes_at_app in Hb. exact (proj1 Hb).
      +
        try rewrite (Z.mod_small (s_ain (g_strm ga))) in K2 by (unfold ga; cbn [set_again g_strm]; lia).
        assert (Ha0' : s_ain (g_strm (in_advance k ga)) = 0).
        { cbn [in_advance set_ain set_src set_strm g_strm s_ain]. lia. }
        ileave. destruct n as [|n'].
        { cbn [gz_direct_loop]. rewrite gunr_munr. apply implM_unr. }
        cbn [gz_direct_loop]. replace (s_ain (g_strm (in_advance k ga)) =? 0) with true
          by (symmetry; apply Z.eqb_eq; exact Ha0').
        rewrite gret_mret. apply implM_ret.
        zstep. zstep. zstep.
        apply (EPI (fun r => r) (in_advance k ga) st1 m2 0);
          [exact Hci2| exact Hfc1| left; reflexivity| intros _; exact Ha0'| intros _ mq Sq dq Hq; exact Hq
          | intros C; discriminate C| intros C; discriminate C| intros C; discriminate C| intros C; discriminate C]. }
    zstep. brf Kp.
    - apply WR. f_equal. rewrite Z.min_l; [reflexivity| unfold GZ_MAXPUT; lia].
    - zstep. apply WR. f_equal. rewrite Z.min_r; [reflexivity| unfold GZ_MAXPUT; lia]. }
  pose (KD := fun x : G * Z => let (g2, r2) := x in
                if r2 =? -1 then gret gops (g2, -1)
                else gret gops (if flush =? Z_FINISH then set_reset 1 g2 else g2, 0)).
  pose (QD := fun (r : G * Z) (st1 : St) (ms1 : machine_state) => implM usegs (KD r) st1 Q ms1).
  (* the write-out loop at 0x185cc: [out] from x.next (a1) to next_out (s8), errno's cell in s3; each round
     clears errno and again (1.4), then writes at most 2^30 bytes; a failed write is the tail at 0x17860 *)
  assert (WL : forall n gh gt st mm po (nov : Z) (ra' t0' t1' t2' a0' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                      (F' : bvmap 5 word) (fc' : bv 32),
     CL gh st mm -> frm0 fc' -> comp_live gh -> b_ptr (g_out gh) = Some po ->
     x_next (g_x gh) < s_nout (g_strm gh) -> (flush = Z_NO_FLUSH -> s_aout (g_strm gh) = 0) ->
     set_xnext (s_nout (g_strm gh)) (set_again 0 gh) = gt ->
     nov = addr po + s_nout (g_strm gh) ->
     implM usegs (gz_wloop gops n gh) st
       (fun r st1 ms1 => (snd r = 0 /\ fst r = gt /\
          exists (ra1 t01 t11 t21 a01 a11 a21 a31 a41 a51 a61 a71 t31 t41 t51 t61 : word) (F1 : bvmap 5 word)
                 (fc1 : bv 32) (m1 : mem),
            ms1 = MS (mkR ra1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t01 t11 t21 (Z_to_bv 64 file) (Z_to_bv 64 (file + 136)) a01
                          a11 a21 a31 a41 a51 a61 a71 (gzw flush) (Z_to_bv 64 (bv_unsigned tp + -164))
                          (Z_to_bv 64 (-2)) (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                          (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                          (Z_to_bv 64 nov) s9 s10 s11 t31 t41 t51 t61)
                     F1 (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x1c4)%Z)) fc1 None m1 (seg_rom usegs)
            /\ frm0 fc1 /\ CL gt st1 m1) \/ (snd r = -1 /\ Q r st1 ms1))
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (Z_to_bv 64 (file + 136)) a0'
                (Z_to_bv 64 (addr po + x_next (g_x gh))) a2' a3' a4' a5' a6' a7' (gzw flush)
                (Z_to_bv 64 (bv_unsigned tp + -164)) (Z_to_bv 64 (-2)) (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                (Z_to_bv 64 nov) s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x168)%Z)) fc' None mm (seg_rom usegs))).
  { induction n as [|n IH]; intros gh gt st mm po nov ra' t0' t1' t2' a0' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc'
           Hci Hfc' Hcl Hpo Hlt Hao_nf Egt Enov.
    { cbn [gz_wloop]. rewrite gunr_munr. apply implM_unr. }
    subst nov.
    pose proof Hci as (bb & Hci' & Hrz & Hbf & Hba).
    pose proof Hci' as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' &
                       Hain' & Hus').
    pose proof Hok' as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    unfold in_int in Hmd', Hfd', Hdir', Hhw', Heo', Hpa', Hlv', Hstr', Hrs', Hsk2', Her2'.
    destruct (Houtk' Hcl) as (Hxn & Hao0 & Hnao).
    pose proof Hcl as (Hsz & Hmw & Hd0).
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    assert (Eoutp : outp = addr po).
    { destruct Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_intror Hd0))) as (p & Ep & ->).
      rewrite Hpo in Ep. inversion Ep. reflexivity. }
    subst outp.
    assert (Hol1 : zlen (b_data (g_out gh)) = g_size gh).
    { rewrite (Hol' (conj Hsz (or_intror Hd0))). rewrite Hmw. cbn. lia. }
    assert (Hpo_rng : 0 < addr po /\ addr po + g_size gh < 2 ^ 63).
    { assert (Hin : In (addr po, addr po + zlen (b_data (g_out gh))) (gz_fp addr dblocks iblocks gh))
        by (right; apply (in_fp addr _ (po, zlen (b_data (g_out gh)))); apply in_owned_out; [exact Hsz| exact Hpo]).
      pose proof Hrng as Hr. rewrite Forall_forall in Hr. specialize (Hr _ Hin). cbn [fst snd] in Hr. lia. }
    assert (Hfn : (forall m0 S d, zrd ((fun r => r && bb) (gz_live gh)) m0 S d -> zrd (gz_live gh) m0 S d)
                  \/ (flush = Z_FINISH /\ s_ain (g_strm gh) = 0)).
    { destruct bb.
      - left. intros m0 S d Hq. cbv beta in Hq. rewrite andb_true_r in Hq. exact Hq.
      - right. split; [| exact (Hba eq_refl)].
        destruct (Z.eq_dec flush Z_FINISH) as [Ef| Nf]; [exact Ef| discriminate (Hbf Nf)]. }
    match goal with |- implM _ _ _ ?P _ => set (Pw := P) end.
    destruct (law_errno_cell _ _ _ _ _ _ _ Henv') as ([ev ER] & TP1 & TP2 & TPO).
    cbn [gz_wloop]. rewrite (proj2 (Z.ltb_lt _ _) Hlt). rewrite gbind_mbind.
    unfold implM. apply impl_from_evt.
    assert (Hin_b0 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    pose proof (proj1 (Forall_forall _ _) TPO _ Hin_b0) as TP3. cbn [fst snd] in TP3.
    change (fp_of addr (owned dblocks iblocks (Some gh))) with (gz_fp addr dblocks iblocks gh) in TPO.
    pose proof (munch_refl [(bv_unsigned tp + -164, bv_unsigned tp + -160)] mm) as MU1.
    pose proof (wmono_refl usegs mm) as WM1.
    pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi'.
    clear Hhead Hzs.
    assert (HSe : store_ok usegs mm (Z_to_bv 64 (bv_unsigned tp + -164)) 4 = true) by (apply (rw_cells_store_ok_at usegs mm (bv_unsigned tp + -164) [C4 ev] 0 (C4 ev) 4); [exact ER| reflexivity| reflexivity| unfold wa; cbn [Z.of_nat]; rewrite Z.add_0_r; reflexivity]).
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => first [rename mx into me | set (me := mx)] end.
    pose proof (bv_unsigned_in_range 64 tp) as TPR. unfold bv_modulus in TPR. change (2 ^ Z.of_N 64) with 18446744073709551616 in TPR.
    assert (MEe : me = write_to_mem mm (wa (bv_unsigned tp + -164 + Z.of_nat 0)) (cbytes (C4 (Z_to_bv 64 0)))).
    { unfold me, wa. cbn [Z.of_nat cbytes]. rewrite Z.add_0_r. reflexivity. }
    pose proof (rw_cells_write usegs mm (bv_unsigned tp + -164) [C4 ev] 0 (C4 ev) (C4 (Z_to_bv 64 0)) ER eq_refl eq_refl ltac:(cbn; trivial)) as ER2.
    rewrite <- MEe in ER2. cbn [cell_upd] in ER2.
    clear MU1 WM1.
    assert (MU1 : munch [(bv_unsigned tp + -164, bv_unsigned tp + -160)] mm me).
    { rewrite MEe. apply munch_write; [apply munch_refl| lia| cbn [cbytes]; rewrite length_le4; change (Z.of_nat 4) with 4; change (2 ^ 64) with 18446744073709551616; lia| ].
      cbn [cbytes]; rewrite length_le4; change (Z.of_nat 4) with 4. unfold inside. cbn. lia. }
    assert (WM1 : wmono usegs mm me) by (rewrite MEe; apply wmono_write; apply wmono_refl).
    assert (Hmi2 : mem_inv usegs me) by (rewrite MEe; apply mem_inv_store_cbytes; [exact Hmi'| cbn; trivial| ]; cbn [csize]; unfold wa; change (Z.of_nat 0) with 0; rewrite Z.add_0_r; exact HSe).
    destruct (law_errno c st mm me (owned dblocks iblocks (Some gh)) (Z_to_bv 64 (bv_unsigned sp + -80))
                (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv' ltac:(rewrite sp_minus by lia; lia)) as [Henve Fre].
    { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & Hx2 & _).
      split; [exact Hx2| exact I]. }
    { exact WM1. }
    { exact Hmi2. }
    { exists (Z_to_bv 64 0). exact ER2. }
    assert (FRn : rw_cells usegs me (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs mm me _ _ FR'). intros x Hx. cbn in Hx.
      first [apply (Labove _ _ _ _ _ _ _ x Fre) | symmetry; apply (Labove _ _ _ _ _ _ _ x Fre)]; [rewrite sp_minus by lia; lia| exact I]. }
    clear FR'. rename FRn into FR'.
    assert (Habovee : forall x : word, bv_unsigned sp <= bv_unsigned x -> me x = mm x).
    { intros x Hx. first [apply (MU1 x) | symmetry; apply (MU1 x)]. cbn. split; [lia| exact I]. }
    assert (Hrele : gz_rel usegs addr (fun r => zrd (r && bb)) zri d_tin d_tout i_tin i_tout dblocks iblocks me file gh).
    { rewrite Efile. apply (gz_rel_keep mm me gh); [rewrite <- Efile; exact Hrel'| lia| |].
      - eapply disj_all_keeps; [exact MU1| exact WM1|]. refine (Forall_impl _ _ TPO).
        intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I].
      - rewrite <- Efile. exact (user_keep_premise mm me sp file gh Hus' Habovee). }
    pose proof (user_src_agree mm me sp file gh Hus' ltac:(intros x Hx; first [apply (MU1 x) | symmetry; apply (MU1 x)];
                  cbn; unfold GZ_OFF_STRM in Hx; split; [lia| exact I])) as Huse.
    clear Hfields Hmem Hz Hdisj Hrng.
    clear nxt inp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2.
    pose proof Hrele as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead0 & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    pose proof Hhead0 as Hhead. unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead0).
    assert (L12 : (12 <= length (pad0_14 gh pad0))%nat) by (eapply gz_head_pad0_len; exact Hhead0).
    clear MU1 WM1 Hhead0.
    pose proof (munch_refl [(file + 76, file + 80)] me) as MU2.
    pose proof (wmono_refl usegs me) as WM2.
    pose proof (Lmi _ _ _ _ _ _ _ Henve) as Hmie.
    zstep.
    try rewrite (Z.mod_small (addr po + s_nout (g_strm gh))) by lia.
    try rewrite (Z.mod_small (addr po + x_next (g_x gh))) by lia.
    try replace (addr po + s_nout (g_strm gh) - (addr po + x_next (g_x gh))) with (s_nout (g_strm gh) - x_next (g_x gh))
      by lia.
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into ma end.
    assert (Hrela : gz_rel usegs addr (fun r => zrd (r && bb)) zri d_tin d_tout i_tin i_tout dblocks iblocks ma file
                      (set_again 0 gh)).
    { rewrite Efile.
      apply (rel_again 0 me ma gh nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 L16 L12);
        rewrite <- ?Efile; assumption. }
    assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    destruct (Lown c st me ma _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henve) as [Henva Hfa].
    { eapply munch_weaken; [| exact MU2]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
    { exact WM2. }
    { exact Hmie. }
    pose proof (user_src_agree me ma sp file gh Huse ltac:(intros x Hx; first [apply (MU2 x) | symmetry; apply (MU2 x)];
                  cbn; unfold GZ_OFF_STRM in Hx; split; [lia| exact I])) as Husa.
    assert (Hfra : frame c s st m ma sp []).
    { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Ltrans _ _ _ _ _ _ _ _ _
               (Lmono _ _ _ _ _ _ _ [] [] Fre Hspm (fun x H => H))
               (Lmono _ _ _ _ _ _ _ [] [] Hfa Hspm (fun x H => H)))). }
    change (owned dblocks iblocks (Some gh)) with (owned dblocks iblocks (Some (set_again 0 gh))) in Henva.
    clear MU2 WM2.
    set (put := (s_nout (g_strm gh) - x_next (g_x gh)) `min` GZ_MAXPUT).
    assert (Hput : 0 < put <= GZ_MAXPUT /\ x_next (g_x gh) + put <= s_nout (g_strm gh)).
    { subst put. unfold GZ_MAXPUT. lia. }
    match goal with |- evt _ ?P _ => set (PW := P) end.
    assert (WR : forall a2v, a2v = Z_to_bv 64 put ->
                 evt usegs PW
                   (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (Z_to_bv 64 (file + 136))
                            (Z_to_bv 64 1073741824) (Z_to_bv 64 (addr po + x_next (g_x gh))) a2v a3' a4' a5' a6' a7'
                            (gzw flush) (Z_to_bv 64 (bv_unsigned tp + -164)) (Z_to_bv 64 (-2))
                            (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                            (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                            (Z_to_bv 64 (addr po + s_nout (g_strm gh))) s9 s10 s11 t3' t4' t5' t6')
                       F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x180)%Z)) fc' None ma (seg_rom usegs))).
    { intros a2v Ea2. subst a2v. subst PW.
      pose proof Hrela as Hrela'.
      destruct Hrela' as (nxta & inpa & outpa & starta & skipa & nia & noa & tia & toa & howa & eofa & pasta & rsta & aoa &
                          pad0a & pad1a & p1a & p2a & Hhead_a & Hzs_a & Hfields_a & Hmem_a & Hz_a & Hdisj_a & Hrng_a).
      assert (Eoutpa : outpa = addr po).
      { destruct Hfields_a as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_intror Hd0))) as (p & Ep & ->).
        change (b_ptr (g_out (set_again 0 gh))) with (b_ptr (g_out gh)) in Ep.
        rewrite Hpo in Ep. inversion Ep. reflexivity. }
      subst outpa.
      zstep. rewrite sx32_wz by lia. zstep. zstep.
      rewrite (Z.mod_small put 4294967296) by (unfold GZ_MAXPUT in Hput; lia).
      zstep.
      assert (Hlput : zlen (lsub (b_data (g_out (set_again 0 gh))) (x_next (g_x gh)) put) = put).
      { unfold zlen, lsub in *. rewrite length_firstn, length_skipn. cbn [set_again g_out]. lia. }
      ileave. eapply implM_bind.
      { eapply (Hwrite (owned dblocks iblocks (Some (set_again 0 gh))) (g_fd (set_again 0 gh))
                  (addr po + x_next (g_x gh)) (lsub (b_data (g_out (set_again 0 gh))) (x_next (g_x gh)) put)).
        - unfold in_int. cbn [set_again g_fd]. lia.
        - rewrite Hlput. unfold GZ_MAXPUT in Hput. lia.
        - exact Henva.
        - split; [change (g_fd (set_again 0 gh)) with (g_fd gh); rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfra Hwr)|].
          split.
          + apply bytes_at_lsub; [| lia| lia| cbn [set_again g_out]; lia].
            destruct Hmem_a as (_ & Hou & _). exact (proj1 (Hou (conj Hsz (or_intror Hd0)))).
          + split; [rewrite gzw_wz; reflexivity|]. split; [reflexivity|]. rewrite Hlput.
            split; [reflexivity|]. left. exists po, (zlen (b_data (g_out (set_again 0 gh)))).
            split; [cbn [owned gz_allocs]; right; apply in_owned_out; [exact Hsz| exact Hpo]|].
            cbn [set_again g_out]. lia.
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc'. }
      intros r st1 ms1 Hpost1.
      destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                          F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
      subst ms1.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x190)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x190)%Z)) by (apply bv_eq; vm_compute; reflexivity).
      assert (Efa : file = addr (g_self (set_again 0 gh))) by exact Efile.
      assert (Habove1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> m1 x = ma x).
      { intros x Hx. apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      assert (Hrel1 : gz_rel usegs addr (fun r => zrd (r && bb)) zri d_tin d_tout i_tin i_tout dblocks iblocks m1 file
                        (set_again 0 gh)).
      { rewrite Efa. apply (gz_rel_keep ma m1 (set_again 0 gh));
          [rewrite <- Efa; exact Hrela| cbn [set_again g_strm]; lia| exact Hkp1|].
        rewrite <- Efa. exact (user_keep_premise ma m1 sp file (set_again 0 gh) Husa Habove1). }
      assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -80)
                      [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree usegs ma m1 _ _ FR'). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      assert (Hblk1 : agree_on ma m1 file 248).
      { eapply keeps_agree_iv; [exact Hkp1| left; reflexivity| cbn [fst snd]; rewrite <- Efa; lia|
          cbn [fst snd]; rewrite <- Efa; unfold GZ_STATE_SIZE; lia]. }
      pose proof (user_src_agree ma m1 sp file (set_again 0 gh) Husa
                    ltac:(intros x Hx; apply Hblk1; unfold GZ_OFF_STRM in Hx; lia)) as Hus1.
      assert (Hci1 : cinv_u8 (fun r => r && bb) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 c s m lo file g (set_again 0 gh) st1 m1).
      { split; [apply (ck_same g gh); [exact Hck'| reflexivity ..]|].
        split; [exact Henv1|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfra (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)))|].
        split; [exact FR1|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel1|]. split; [apply gz_ok_again; [exact Hok'| unfold in_int; lia]|].
        split; [exact Hfresh'|]. split; [exact Hmsg'|]. split; [exact Houtk'|]. split; [exact Hain'|].
        exact Hus1. }
      clear Hhead Hzs FR' Hhead_a Hzs_a.
      destruct r as [k|e]; cbv iota in HR1.
      2: { (* the write failed (0x18674): errno, then the tail [ERRC]; 1.4 (A): write_spec_e's errno is not EAGAIN,
              so again stays 0 *)
           destruct HR1 as (Heq & Ea0 & Henoq & Hwref & Hnag). subst e0. cbv beta iota.
           pose proof (law_errno_at _ _ _ _ _ _ _ _ Henv1 Henoq) as ERv. change Usegs.usegs with usegs in ERv.
           assert (Hstw : flush = Z_NO_FLUSH -> g_size g <> 0 -> stale_ok wr_refused st1 (set_again 0 gh)).
           { intros Hnf _. split; [| intros Ed; exfalso; exact (Ed Hd0)].
             intros _. split; [exact (Hao_nf Hnf)|]. split; [exact Hlt|].
             split; [rewrite Hlput in Hwref; exact Hwref| exact Hrz]. }
           unfold implM. apply impl_from_evt.
           zstep. zstep. first [if_lit | idtac].
           zstep. rewrite ?sx32_wz by lia. zstep. zstep. brf Kb.
           - (* not EAGAIN: errno stays in a0 *)
             assert (Hne : e <> 11) by (intros E; apply Kb; rewrite E; reflexivity).
             assert (Hbl : blocked e = false) by (unfold blocked, EAGAIN; apply Z.eqb_neq; exact Hne).
             ileave. rewrite Hbl.
             assert (Ega : set_again 0 (set_again 0 gh) = set_again 0 gh) by reflexivity. rewrite Ega.
             eapply implM_mono.
             { apply (ERRC (fun r => r && bb) (set_again 0 gh) st1 m1 e).
               - exact Hci1.
               - exact Hfc1.
               - exact Hsz.
               - exact Heq.
               - exact Hfn.
               - exact Hstw.
               - reflexivity. }
             intros rq stq msq HQ. unfold QE in HQ. unfold Pw. right. exact HQ.
           - (* EAGAIN: excluded by write_spec_e (1.4 (A)) *)
             assert (E11 : e = 11)
               by (first [exact Kb| apply (mod64_int_eq_l _ 11 Kb); lia|
                          rewrite ?unsigned_lit_wrap in Kb; apply (mod64_int_eq_l _ 11 Kb); lia]).
             exfalso. apply Hnag. rewrite E11. reflexivity. }
      destruct HR1 as (_ & Hk & ->). rewrite Hlput in Hk.
      assert (Hkb : 0 <= k <= GZ_MAXPUT /\ x_next (g_x gh) + k <= s_nout (g_strm gh)) by lia.
      pose proof Hrel1 as Hrel1'.
      destruct Hrel1' as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 &
                          ao1 & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
      unfold gz_head in Hhead1. unfold GZ_OFF_STRM, zs_head in Hzs1.
      assert (Eo1 : outp1 = addr po /\ nxt1 = addr po + x_next (g_x gh) /\ no1 = addr po + s_nout (g_strm gh)).
      { destruct Hfields1 as (_ & Hfo & Hfx & _ & _ & _ & _ & Hfcl & _).
        destruct (Hfo (conj Hsz (or_intror Hd0))) as (p & Ep & Eop).
        change (b_ptr (g_out (set_again 0 gh))) with (b_ptr (g_out gh)) in Ep.
        rewrite Hpo in Ep. inversion Ep; subst p.
        split; [exact Eop|]. split.
        - rewrite (Hfx (conj Hsz (or_intror Hd0))); [rewrite Eop; reflexivity|]. intros Hr.
          assert (Hmwa : g_mode (set_again 0 gh) = GZ_WRITE) by exact Hmw.
          first [rewrite Hmwa in Hr| rewrite Hmw in Hr]. unfold GZ_WRITE, GZ_READ in Hr. discriminate.
        - destruct (Hfcl Hcl) as [Eno _]. rewrite Eno, Eop. reflexivity. }
      destruct Eo1 as (-> & -> & ->).
      pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
      pose proof (munch_refl [(file + 8, file + 16)] m1) as MUs. pose proof (wmono_refl usegs m1) as WMs.
      cbv beta iota.
      unfold implM. apply impl_from_evt.
      zstep. rewrite (land_sign31 k) by (unfold GZ_MAXPUT in Hkb; lia).
      zstep. first [if_lit | idtac].
      zstep. zstep. rewrite ?(land_31 k) by (unfold GZ_MAXPUT in Hkb; lia). zstep.
      zstep. br_trap. do 4 zstep. br_trap.
      zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m2 end.
      rewrite ?(Z.add_comm k (addr po + x_next (g_x gh))) in *.
      (* the handle is [set_xnext (x.next + k) (set_again 0 gh)] now *)
      assert (Hin_b1 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some (set_again 0 gh)))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efa; reflexivity).
      destruct (Lown c st1 m1 m2 _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv1) as [Henv2 Hf2].
      { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b1 Hx). lia. }
      { exact WMs. }
      { exact Hmi1. }
      assert (Hrel2 : gz_rel usegs addr (fun r => zrd (r && bb)) zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file
                        (set_xnext (x_next (g_x gh) + k) (set_again 0 gh))).
      { rewrite Efa.
        apply (rel_hz (file + 8) (file + 16) m1 m2 (set_again 0 gh) (set_xnext (x_next (g_x gh) + k) (set_again 0 gh))
                 (addr po + x_next (g_x gh)) inp1 (addr po) start1 skip1 ni1 (addr po + s_nout (g_strm gh)) ti1 to1
                 how1 eof1 past1 rst1 ao1 (addr po + x_next (g_x gh) + k) start1 skip1
                 (addr po + s_nout (g_strm gh)) how1 eof1 past1 rst1 ao1 pad01 pad11 p11 p21);
          try reflexivity.
        - exact Hfields1.
        - exact Hmem1.
        - rewrite <- Efa. exact Hz1.
        - exact Hdisj1.
        - exact Hrng1.
        - exact MUs.
        - exact WMs.
        - rewrite <- Efa. lia.
        - rewrite <- Efa. lia.
        - rewrite <- Efa. exact Hhead1.
        - rewrite <- Efa. exact Hzs1.
        - destruct Hfields1 as (Hf1 & Hf2' & _ & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
          split; [exact Hf1|]. split; [exact Hf2'|]. split; [intros _ _; cbn [set_xnext set_x g_x x_next]; lia|].
          split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
      pose proof (user_src_agree m1 m2 sp file (set_xnext (x_next (g_x gh) + k) (set_again 0 gh)) Hus1
                    ltac:(intros x Hx; apply (MUs x); unfold GZ_OFF_STRM in Hx; cbn; split; [lia| exact I])) as Hus2.
      assert (Hci2 : CL (set_xnext (x_next (g_x gh) + k) (set_again 0 gh)) st1 m2).
      { exists bb. split; [| split; [exact Hrz| split; [exact Hbf| exact Hba]]].
        split; [apply (ck_same g gh); [exact Hck'| reflexivity ..]|].
        split; [rewrite owned_xnext; exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfra (Ltrans _ _ _ _ _ _ _ _ _
                         (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))
                         (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))))|].
        split; [exact FR1|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel2|]. split; [apply gz_ok_xnext; [apply gz_ok_again; [exact Hok'| unfold in_int; lia]| cbn [set_again g_size]; lia]|].
        split; [split; [intros Hs0; exfalso; exact (Hsz Hs0)| intros Hdd; first [exfalso; apply Hdd; assumption | match goal with H : fresh_ok _ |- _ => exact (proj2 H Hdd) end]]|]. split; [exact Hmsg'|].
        split; [unfold out_ok; intros _; cbn; lia|].
        split; [exact Hain'|].
        exact Hus2. }
      zstep. brf K2.
      +
        rewrite ?unsigned_lit_wrap in K2. rewrite ?Z.mod_small in K2 by lia.
        ileave.
        replace (addr po + x_next (g_x gh) + k)
          with (addr po + x_next (g_x (set_xnext (x_next (g_x gh) + k) (set_again 0 gh)))) by (cbn; lia).
        eapply IH; [exact Hci2| exact Hfc1| exact Hcl| exact Hpo| cbn; lia| exact Hao_nf|
                    rewrite <- Egt; unfold set_xnext, set_x, set_again; cbn; reflexivity| reflexivity].
      +
        rewrite ?unsigned_lit_wrap in K2. rewrite ?Z.mod_small in K2 by lia.
        assert (Exn : x_next (g_x gh) + k = s_nout (g_strm gh)) by lia.
        ileave. destruct n as [|n'].
        { cbn [gz_wloop]. rewrite gunr_munr. apply implM_unr. }
        cbn [gz_wloop].
        rewrite (proj2 (Z.ltb_ge _ _)) by (cbn [set_xnext set_x set_again g_x g_strm x_next]; lia).
        rewrite gret_mret. apply implM_ret. apply evt_done.
        unfold Pw. cbn [fst snd]. left. split; [reflexivity|]. split; [rewrite <- Egt, <- Exn; reflexivity|].
        do 19 eexists. split; [reflexivity|]. split; [exact Hfc1|].
        rewrite <- Egt, <- Exn. exact Hci2. }
    zstep. brf Kp.
    - rewrite signed64_small in Kp by lia.
      apply WR. f_equal. subst put. rewrite Z.min_l; [reflexivity| unfold GZ_MAXPUT; lia].
    - rewrite signed64_small in Kp by lia.
      zstep. apply WR. f_equal. subst put. rewrite Z.min_r; [reflexivity| unfold GZ_MAXPUT; lia]. }
  assert (EXITC : forall gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8'
                               t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     CL gh st mm -> frm0 fc' -> comp_live gh -> s_ain (g_strm gh) = 0 ->
     implM usegs (KD (gh, 0)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) s2' a0' a1' a2' a3'
                a4' a5' a6' a7' (gzw flush) s3' s4' s5' s6' s7' s8' s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x204)%Z)) fc' None mm (seg_rom usegs))).
  { intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' t3' t4' t5' t6' F' fc'
           Hci Hfc' Hcl Ha0.
    pose proof Hci as (bb & Hci' & Hrz & Hbf & Hba).
    pose proof Hci' as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' &
                       Hain' & Hus').
    pose proof Hcl as (Hsz & Hmw & Hd0).
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    cbv beta iota delta [KD]. change (0 =? -1) with false. cbv iota.
    rewrite gret_mret. apply implM_ret.
    zstep. zstep. zstep. brf Kf.
    -
      assert (Hf4 : flush <> Z_FINISH) by (unfold Z_FINISH; rewrite gzw_unsigned, Z.mod_small in Kf by lia; exact Kf).
      rewrite (proj2 (Z.eqb_neq _ _) Hf4).
      assert (HciE : CI gh st mm).
      { unfold CI. eapply cinv_u8_mono; [exact Hci'|]. intros S d0 Hz0. cbv beta in Hz0 |- *.
        rewrite (Hbf Hf4), andb_true_r in Hz0. exact Hz0. }
      apply (EPI (fun r => r) gh st mm 0);
        [exact HciE| exact Hfc'| left; reflexivity| intros _; exact Ha0| intros _ mq Sq dq Hq; exact Hq
        | intros C; discriminate C| intros C; discriminate C| intros C; discriminate C| intros C; discriminate C].
    - assert (Hf4 : flush = Z_FINISH) by (unfold Z_FINISH; rewrite gzw_unsigned, Z.mod_small in Kf by lia; exact Kf).
      rewrite (proj2 (Z.eqb_eq _ _) Hf4).
      pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi'.
      pose proof (munch_refl [(file + 104, file + 108)] mm) as MUs. pose proof (wmono_refl usegs mm) as WMs.
      zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into mr end.
      assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
      destruct (Lown c st mm mr _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv') as [Henv2 Hf2].
      { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
      { exact WMs. }
      { exact Hmi'. }
      assert (Hrel2 : gz_rel usegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks mr file
                        (set_reset 1 gh)).
      { rewrite Efile.
        apply (rel_hz (file + 104) (file + 108) mm mr gh (set_reset 1 gh) nxt inp outp start skip ni no ti to how eof
                 past rst ao nxt start skip no how eof past 1 ao pad0 pad1 p1 p2); try reflexivity.
        - exact Hfields.
        - exact Hmem.
        -
          rewrite <- Efile. unfold gz_zstate in Hz |- *.
          rewrite (gz_live_write (set_reset 1 gh) Emode'). cbn [set_reset g_strm g_reset].
          destruct (s_z (g_strm gh)) as [|d|i]; [exact Hz| |exact Hz].
          destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
          cbv beta in Hzr |- *. rewrite (gz_live_write gh Emode'), Hrz in Hzr.
          destruct bb; [exact (Hzrd_weak _ _ _ Hzr)| exact Hzr].
        - exact Hdisj.
        - exact Hrng.
        - exact MUs.
        - exact WMs.
        - rewrite <- Efile. lia.
        - rewrite <- Efile. lia.
        - rewrite <- Efile. exact Hhead.
        - rewrite <- Efile. exact Hzs.
        - destruct Hfields as (Hf1 & Hf2' & Hf3 & Hf4' & Hf5 & Hf6 & Hf7 & Hf8).
          split; [exact Hf1|]. split; [exact Hf2'|]. split; [exact Hf3|]. split; [exact Hf4'|].
          split; [intros _; split; [reflexivity| destruct (Hf5 ltac:(rewrite Emode'; unfold GZ_WRITE, GZ_READ; discriminate))
                                                  as [_ Ep]; exact Ep]|].
          split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
      assert (Hci2 : CI (set_reset 1 gh) st mr).
      { split; [apply (ck_same g gh); [exact Hck'| reflexivity ..]|].
        split; [rewrite owned_reset; exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H)))|].
        split; [exact FR'|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel2|]. split; [apply gz_ok_reset; [exact Hok'| unfold in_int; lia]|].
        split; [split; [intros Hs0; exfalso; exact (Hsz Hs0)| intros Hdd; first [exfalso; apply Hdd; assumption | match goal with H : fresh_ok _ |- _ => exact (proj2 H Hdd) end]]|]. split; [exact Hmsg'|].
        split; [exact Houtk'|]. split; [exact Hain'|].
        exact (user_src_agree mm mr sp file (set_reset 1 gh) Hus'
                 ltac:(intros x Hx; apply (MUs x); unfold GZ_OFF_STRM in Hx; cbn; split; [lia| exact I])). }
      apply (EPI (fun r => r) (set_reset 1 gh) st mr 0);
        [exact Hci2| exact Hfc'| left; reflexivity| intros _; exact Ha0| intros _ mq Sq dq Hq; exact Hq
        | intros C; discriminate C| intros C; discriminate C| intros C; discriminate C| intros C; discriminate C]. }
  (* the loop at 0x18598: [prev] in a0, avail_out in a1 *)
  assert (DL : forall n gh st mm (prev : Z) (ra' t0' t1' t2' a2' a3' a4' a5' a6' a7' s3' s8' t3' t4' t5' t6' : word)
                      (F' : bvmap 5 word) (fc' : bv 32),
     CL gh st mm -> frm0 fc' -> comp_live gh -> in_int prev ->
     implM usegs (gz_dloop gops gfuel n gh flush prev) st QD
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (Z_to_bv 64 (file + 136)) (gzw prev)
                (Z_to_bv 64 (s_aout (g_strm gh))) a2' a3' a4' a5' a6' a7' (gzw flush) s3'
                (Z_to_bv 64 (-2)) (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                s8' s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x128)%Z)) fc' None mm (seg_rom usegs))).
  { induction n as [|n IH]; intros gh st mm prev ra' t0' t1' t2' a2' a3' a4' a5' a6' a7' s3' s8' t3' t4' t5' t6' F' fc'
           Hci Hfc' Hcl Hprev.
    { cbn [gz_dloop]. rewrite gunr_munr. apply implM_unr. }
    cbn [gz_dloop]. rewrite gbind_mbind.
    match goal with |- implM _ (mbind (if _ then ?t else _) ?k) _ _ _ => set (WOt := t); set (K2 := k) end.
    assert (DF : forall g2 st2 m2 (ra2 t02 t12 t22 a02 a12 a22 a32 a42 a52 a62 a72 s82 t32 t42 t52 t62 : word)
                        (F2 : bvmap 5 word) (fc2 : bv 32),
       CL g2 st2 m2 -> frm0 fc2 -> comp_live g2 -> 0 < s_aout (g_strm g2) ->
       implM usegs (K2 (g2, 0)) st2 QD
         (MS (mkR ra2 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t02 t12 t22 (Z_to_bv 64 file) (Z_to_bv 64 (file + 136)) a02 a12 a22 a32
                  a42 a52 a62 a72 (gzw flush) (Z_to_bv 64 (s_aout (g_strm g2))) (Z_to_bv 64 (-2))
                  (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                  (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                  s82 s9 s10 s11 t32 t42 t52 t62)
             F2 (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x1ec)%Z)) fc2 None m2 (seg_rom usegs))).
    { intros g2 st2 m2 ra2 t02 t12 t22 a02 a12 a22 a32 a42 a52 a62 a72 s82 t32 t42 t52 t62 F2 fc2 Hci2 Hfc2 Hcl2 Hao2.
      pose proof Hci2 as (bb2 & Hci2' & Hrz2 & Hbf2 & Hba2).
      pose proof Hci2' as (Hck2 & Henv2 & Hfr2 & FR2 & Efile2 & Efd2 & Emode2 & Hrel2 & Hok2 & Hfresh2 & Hmsg2 &
                           Houtk2 & Hain2 & Hus2).
      pose proof Hok2 as (Hhave2 & Hnext2 & Hpos2 & Hmd2 & Hfd2 & Hsz2' & Hwnt2 & Hdir2 & Hhw2 & Hst2 & Heo2 & Hpa2 &
                          Hlv2 & Hstr2 & Hrs2 & Hsk2 & Hsk22 & Her22 & Hai2 & Hno2 & Hao2' & Hil2 & Hol2' & Hpt2 & Hpl2 & ?Hag).
      unfold in_int in Hmd2, Hfd2, Hdir2, Hhw2, Heo2, Hpa2, Hlv2, Hstr2, Hrs2, Hsk22, Her22.
      destruct (Houtk2 Hcl2) as (Hxn2 & Hao02 & Hnao2). pose proof Hcl2 as (Hsz2 & Hmw2 & Hd02).
      pose proof Hrel2 as Hrel2'.
      destruct Hrel2' as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 &
                          pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
      assert (Hpi2 : exists pi2, b_ptr (g_in g2) = Some pi2 /\ inp2 = addr pi2).
      { destruct Hfields2 as (Hfi & _). exact (Hfi Hsz2). }
      destruct Hpi2 as (pi2 & Hpi2 & Einp2).
      assert (Hpo2 : exists po2, b_ptr (g_out g2) = Some po2 /\ outp2 = addr po2).
      { destruct Hfields2 as (_ & Hfo & _). exact (Hfo (conj Hsz2 (or_intror Hd02))). }
      destruct Hpo2 as (po2 & Hpo2 & Eoutp2). subst inp2 outp2.
      assert (Eo2 : no2 = addr po2 + s_nout (g_strm g2) /\ ao2 = s_aout (g_strm g2)).
      { destruct Hfields2 as (_ & _ & _ & _ & _ & _ & _ & Hfcl & _). exact (Hfcl Hcl2). }
      destruct Eo2 as (-> & ->).
      assert (Hol2 : zlen (b_data (g_out g2)) = g_size g2).
      { rewrite (Hol2' (conj Hsz2 (or_intror Hd02))). rewrite Hmw2. cbn. lia. }
      cbv beta iota zeta delta [K2]. change (0 =? -1) with false. cbv beta iota zeta.
      destruct (s_z (g_strm g2)) as [|d|i] eqn:Ez2;
        [rewrite gunr_munr; apply implM_unr| | rewrite gunr_munr; apply implM_unr].
      rewrite (in_read_long gops _ g2 _ (GzStale.gz_mem_long usegs addr dblocks iblocks m2 g2 _ _ _ Hmem2)). cbv beta.
      pose proof Hz2 as Hz2'. unfold gz_zstate in Hz2'. rewrite Ez2 in Hz2'. destruct Hz2' as (Hzr2 & Eti2 & Eto2).
      cbv beta in Hzr2. rewrite (gz_live_write g2 Hmw2), Hrz2 in Hzr2. change ((0 =? 0) && bb2) with bb2 in Hzr2.
      subst ti2 to2.
      destruct (ni_norm m2 g2 (addr pi2) (addr po2) nxt2 start2 skip2 ni2 (addr po2 + s_nout (g_strm g2)) how2 eof2
                  past2 rst2 (s_aout (g_strm g2)) Hfields2 Hmem2 Hrng2 Hsz2 ltac:(lia)) as [Hfields2n Hmem2n].
      rewrite (zs_head_mod ni2) in Hzs2.
      set (ni' := ni2 mod 2 ^ 64) in *.
      set (w := lsub (b_data (g_out g2)) (s_nout (g_strm g2)) (s_aout (g_strm g2))).
      assert (Ew : zlen w = s_aout (g_strm g2))
        by (unfold w, lsub, zlen in *; rewrite length_firstn, length_skipn; lia).
      rewrite <- Ew.
      unfold implM. apply impl_from_evt. zstep. zstep. zstep. ileave.
      lazymatch goal with
      | |- implM ?sg ?G ?s ?Q ?ms =>
          let e := constr:(gd_deflate gops d (in_avail g2) (zlen w) flush) in
          let G' := eval pattern e in G in
          lazymatch G' with ?k _ => refine (implM_pure e k s Q ms _) end
      end.
      rewrite <- (gret_mret _ (gd_deflate gops d (in_avail g2) (zlen w) flush)).
      eapply implM_bind.
      { eapply (Hdefl (owned dblocks iblocks (Some g2)) (addr (g_self g2) + GZ_OFF_STRM) ni'
                  (addr po2 + s_nout (g_strm g2)) flush d bb2 (in_avail g2) w p12 p22
                  (zkeep g2 (addr pi2) (addr po2) (s_nout (g_strm g2)))).
        - exact Hfl.
        - destruct (Z.eq_dec flush Z_FINISH) as [E|E]; [right; exact E| left; exact (Hbf2 E)].
        - lia.
        - rewrite (in_avail_len0 m2 g2 _ _ _ Hmem2) by lia. lia.
        - destruct (defl_in_sep m2 g2 pi2 po2 d (addr pi2) (addr po2) nxt2 start2 skip2 ni'
                      (addr po2 + s_nout (g_strm g2)) how2 eof2 past2 rst2 (s_aout (g_strm g2))
                      Hcl2 Hpi2 Hpo2 Ez2 Hfields2n Hmem2n Hdisj2 ltac:(lia) Houtk2 Hol2) as [E|[E|E]];
            [left; exact E| right; left; exact E| right; right; rewrite Ew; exact E].
        - unfold dstate_fp.
          replace (addr po2 + s_nout (g_strm g2) + zlen w) with (addr po2 + (s_nout (g_strm g2) + zlen w)) by lia.
          apply (zkeep_disj g2 pi2 po2 d (s_nout (g_strm g2)) (s_nout (g_strm g2) + zlen w) Hsz2 Hpi2 Hpo2 Ez2 Hdisj2);
            lia.
        - replace (addr po2 + s_nout (g_strm g2) + zlen w) with (addr po2 + (s_nout (g_strm g2) + zlen w)) by lia.
          apply (owned_in_live g2 pi2 po2 d (s_nout (g_strm g2)) (s_nout (g_strm g2) + zlen w) Hsz2 Hpi2 Hpo2 Ez2);
            lia.
        - apply (win_apart g2 pi2 po2 d (s_nout (g_strm g2)) (zlen w) Hsz2 Hpi2 Hpo2 Ez2 Hdisj2); lia.
        - exact Henv2.
        - split.
          { rewrite (in_avail_len0 m2 g2 _ _ _ Hmem2) by lia. rewrite Ew, <- Efile2. exact Hzs2. }
          split; [rewrite <- Efile2; exact Hzr2|].
          split.
          { destruct (Z.eq_dec (s_ain (g_strm g2)) 0) as [E0|E0].
            - rewrite (in_avail_nil g2 E0). apply bytes_at_nil. pose proof (Z.mod_pos_bound ni2 (2 ^ 64)). lia.
            - exact (avail_bytes m2 g2 (addr pi2) (addr po2) ni' nxt2 start2 skip2 (addr po2 + s_nout (g_strm g2)) how2
                       eof2 past2 rst2 (s_aout (g_strm g2)) Hfields2n Hmem2n Hsz2 E0 ltac:(lia)). }
          split.
          { pose proof Hmem2 as (_ & Hou & _). pose proof (Hou (conj Hsz2 (or_intror Hd02))) as Ho.
            rewrite <- (firstn_skipn (Z.to_nat (s_nout (g_strm g2))) (b_data (g_out g2))), gzbytes_app in Ho.
            apply u8arr_app in Ho. destruct Ho as [_ Ho2].
            unfold gz_bytes at 1 in Ho2. rewrite length_map, length_firstn in Ho2.
            replace (addr po2 + Z.of_nat (Nat.min (Z.to_nat (s_nout (g_strm g2))) (length (b_data (g_out g2)))))
              with (addr po2 + s_nout (g_strm g2)) in Ho2 by (unfold zlen in *; lia).
            unfold w. rewrite (lsub_tail _ _ (s_aout (g_strm g2))) by (unfold zlen in *; lia). exact Ho2. }
          split; [rewrite <- Efile2; reflexivity|]. split; [reflexivity|].
          split.
          { apply (in_place_live m2 g2 pi2 po2 d (addr pi2) (addr po2) nxt2 start2 skip2 ni'
                     (addr po2 + s_nout (g_strm g2)) how2 eof2 past2 rst2 (s_aout (g_strm g2)) sp _ file
                     Hcl2 Hpi2 Hpo2 Ez2 Hfields2n Hmem2n Hdisj2 ltac:(lia) Hus2).
            - pose proof (rw_cells_bytes_at usegs _ _ _ Hzs2) as Hb. unfold zs_head in Hb. cbn [cells_bytes cbytes] in Hb.
              apply bytes_at_app in Hb. exact (proj1 Hb).
            - rewrite sp_minus by lia. lia. }
          apply kx_off_owned. apply zkeep_owned; [exact Hsz2| exact Hpi2| exact Hpo2| lia].
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc2. }
      intros [[[d' used] outb] rc] st3 ms3 Hpost3.
      destruct Hpost3 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                          F3 & fc3 & m3 & Ems & Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      subst ms3.
      destruct HR3 as (Ea0 & Hrc & Hused & Hob & Ed & (p13 & p23 & Hzs3) & Hwin3 & b' & Hzr3 & Hli3 & Hfa3 & Hrc3 &
                       Hai3 & Hbe3).
      subst e0.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x1f8)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x1f8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
      rewrite (in_avail_len0 m2 g2 _ _ _ Hmem2) in Hused, Hzs3, Hfa3, Hai3 by lia.
      rewrite Ew in Hob, Hzs3.
      cbv beta iota.
      set (g3 := out_put outb (in_advance used (set_z (ZDef d') g2))).
      assert (Habove3 : forall x : word, bv_unsigned sp <= bv_unsigned x -> m3 x = m2 x).
      { intros x Hx. apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }
      assert (FR3 : rw_cells usegs m3 (bv_unsigned sp + -80)
                      [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree usegs m2 m3 _ _ FR2). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }
      assert (Hus_ag : forall bs off, s_src (g_strm g2) = SrcUser bs off -> s_ain (g_strm g2) <> 0 ->
                forall ua, ni' = ua + off -> 0 < ua -> agree_on m2 m3 ua (zlen bs)).
      { intros bs off Esrc Ha ua Eni Hua.
        pose proof Hmem2n as (_ & _ & Husr & _ & _). specialize (Husr Ha). rewrite Esrc in Husr.
        destruct Husr as (ua0 & Eni0 & _ & _ & Hua0 & Hub0 & Ho0 & Hob0).
        apply (user_keep_premise m2 m3 sp file g2 Hus2 Habove3 bs off ua Esrc Ha Hua); [lia|].
        rewrite <- Eni. exact (rw_cells_prefix usegs _ _ [C8 (Z_to_bv 64 ni')] _ Hzs2). }
      assert (Hlen3 : zlen (lput (b_data (g_out g2)) (s_nout (g_strm g2)) outb) = zlen (b_data (g_out g2)))
        by (apply lput_len; lia).
      assert (Hrel3 : gz_rel usegs addr (fun r => zrd (r && b')) zri d_tin d_tout i_tin i_tout dblocks iblocks m3 file g3).
      { rewrite Efile2.
        apply (rel_defl m2 m3 g2 d d' used outb pi2 po2 nxt2 (addr pi2) (addr po2) start2 skip2 ni'
                 (addr po2 + s_nout (g_strm g2)) how2 eof2 past2 rst2 (s_aout (g_strm g2)) pad02 pad12 p13 p23
                 Hcl2 Houtk2 Hpi2 Hpo2 Ez2).
        - rewrite <- Efile2. exact Hhead2.
        - exact Hfields2n.
        - exact Hmem2n.
        - exact Hdisj2.
        - exact Hrng2.
        - exact Hol2.
        - exact Hkp3.
        - exact Hus_ag.
        - exact Hused.
        - exact Hob.
        - exact Ed.
        - exact Hzs3.
        - rewrite (gz_live_write g2 Hmw2), Hrz2. exact Hzr3.
        - exact Hwin3. }
      assert (Hci3 : CL g3 st3 m3).
      { exists b'. split; [| split; [exact Hrz2| split]].
        2: { intros Hf4. apply Hli3; [exact Hf4| exact (Hbf2 Hf4)]. }
        2: { intros Hb'. unfold g3.
             cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain].
             destruct bb2; [pose proof (Hfa3 Hb' (or_introl eq_refl)); lia| pose proof (Hba2 eq_refl); lia]. }
        split; [unfold g3; apply ck_defl; [exact Hck2| lia]|].
        split; [unfold g3; rewrite (owned_defl g2 d d' used outb Ez2 Ed Hlen3); exact Henv3|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr2 (Lmono _ _ _ _ _ _ _ [] [] Hfr3 Hspm (fun x H => H)))|].
        split; [exact FR3|].
        split; [exact Efile2|]. split; [exact Efd2|]. split; [exact Emode2|].
        split; [exact Hrel3|].
        split; [apply gz_ok_defl; [exact Hok2| exact Houtk2| exact Hcl2| exact Hol2| exact Hused| exact Hob]|].
        split; [split; [intros Hs0; exfalso; exact (Hsz2 Hs0)| intros Hdd; first [exfalso; apply Hdd; assumption | match goal with H : fresh_ok _ |- _ => exact (proj2 H Hdd) end]]|]. split; [exact Hmsg2|].
        split; [apply out_ok_defl; [exact Houtk2| exact Hcl2| exact Hob]|].
        split; [unfold g3; cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm
                                g_strm s_ain]; lia|].
        unfold g3. apply (user_src_advance m2 m3 sp file g2 (addr pi2) (addr po2) ni' used Hus2 Hmem2n).
        - pose proof (rw_cells_bytes_at usegs _ _ _ Hzs2) as Hb. unfold zs_head in Hb. cbn [cells_bytes cbytes] in Hb.
          apply bytes_at_app in Hb. exact (proj1 Hb).
        - pose proof (rw_cells_bytes_at usegs _ _ _ Hzs3) as Hb. unfold zs_head in Hb. cbn [cells_bytes cbytes] in Hb.
          apply bytes_at_app in Hb. rewrite <- Efile2 in Hb. exact (proj1 Hb).
        - lia. }
      unfold GZ_OFF_STRM, zs_head in Hzs3. rewrite <- Efile2 in Hzs3.
      unfold implM. apply impl_from_evt.
      zstep. brf Kerr.
      -
        assert (Erc : rc = Z_STREAM_ERROR).
        { unfold Z_STREAM_ERROR. rewrite gzw_unsigned in Kerr. unfold in_int in Hrc. exact (mod64_neg2 rc Hrc Kerr). }
        exfalso. unfold Z_OK, Z_STREAM_END, Z_BUF_ERROR, Z_STREAM_ERROR in Hrc3, Erc. lia.
      - assert (Erc : rc <> Z_STREAM_ERROR)
          by (unfold Z_STREAM_ERROR; intros E; apply Kerr; rewrite E; vm_compute; reflexivity).
        assert (Hzo : 0 <= zlen outb) by (unfold zlen; lia).
        zstep. rewrite ?sx32_wz by lia. zstep. brf Kh.
        +
          assert (Hob0 : zlen outb <> 0)
            by (rewrite ?unsigned_lit_wrap in Kh; rewrite ?Z.mod_small in Kh by (unfold zlen in *; lia_nd); lia_nd).
          ileave. rewrite ?(proj2 (Z.eqb_neq _ _) Erc).
          replace (zlen w - s_aout (g_strm g3) =? 0) with false
            by (symmetry; apply Z.eqb_neq; unfold g3;
                cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_aout];
                lia_nd).
          rewrite Ew.
          eapply IH; [exact Hci3| exact Hfc3| exact Hcl2| exact Hrc].
        +
          assert (Hob0 : zlen outb = 0)
            by (rewrite ?unsigned_lit_wrap in Kh; rewrite ?Z.mod_small in Kh by (unfold zlen in *; lia_nd); lia_nd).
          ileave. rewrite ?(proj2 (Z.eqb_neq _ _) Erc).
          replace (zlen w - s_aout (g_strm g3) =? 0) with true
            by (symmetry; apply Z.eqb_eq; unfold g3;
                cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_aout];
                lia_nd).
          rewrite gret_mret. apply implM_ret. apply evt_done.
          cbv delta [QD]. cbv beta. eapply EXITC; [exact Hci3| exact Hfc3| exact Hcl2|].
          unfold g3. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain].
          assert (Hw0 : zlen outb < zlen w) by lia.
          destruct Hrc3 as [Er|[Er|Er]];
            [pose proof (Hai3 (or_introl Er) Hw0); lia| pose proof (Hai3 (or_intror Er) Hw0); lia|].
          destruct bb2; [| pose proof (Hba2 eq_refl); lia].
          pose proof (Hbe3 Er eq_refl) as Ein0.
          assert (Elen0 : zlen (in_avail g2) = s_ain (g_strm g2)) by (apply (in_avail_len0 m2 g2 _ _ _ Hmem2); lia).
          rewrite Ein0 in Elen0. change (zlen (@nil Z)) with 0 in Elen0. lia. }
    assert (PW : forall g1 st1 m1 (ra1 t01 t11 t21 a01 a21 a31 a41 a51 a61 a71 s31 s81 t31 t41 t51 t61 : word)
                        (F1 : bvmap 5 word) (fc1 : bv 32),
       CL g1 st1 m1 -> frm0 fc1 -> comp_live g1 ->
       evt usegs (fun ms => implM usegs (K2 (if s_aout (g_strm g1) =? 0
                                              then set_xnext 0 (set_nout 0 (set_aout (g_size g1) g1)) else g1, 0))
                                   st1 QD ms)
         (MS (mkR ra1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t01 t11 t21 (Z_to_bv 64 file) (Z_to_bv 64 (file + 136)) a01
                  (Z_to_bv 64 (s_aout (g_strm g1))) a21 a31 a41 a51 a61 a71 (gzw flush) s31
                  (Z_to_bv 64 (-2)) (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                  (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                  s81 s9 s10 s11 t31 t41 t51 t61)
             F1 (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x1c8)%Z)) fc1 None m1 (seg_rom usegs))).
    { intros g1 st1 m1 ra1 t01 t11 t21 a01 a21 a31 a41 a51 a61 a71 s31 s81 t31 t41 t51 t61 F1 fc1 Hci1 Hfc1 Hcl1.
      pose proof Hci1 as (bb1 & Hci1' & Hrz1 & Hbf1 & Hba1).
      pose proof Hci1' as (Hck1 & Henv1 & Hfr1 & FR1 & Efile1 & Efd1 & Emode1 & Hrel1 & Hok1 & Hfresh1 & Hmsg1 &
                           Houtk1 & Hain1 & Hus1).
      pose proof Hok1 as (Hhave1 & Hnext1 & Hpos1 & Hmd1 & Hfd1 & Hsz1' & Hwnt1 & Hdir1 & Hhw1 & Hst1 & Heo1 & Hpa1 &
                          Hlv1 & Hstr1 & Hrs1 & Hsk1 & Hsk21 & Her21 & Hai1 & Hno1 & Hao1' & Hil1 & Hol1' & Hpt1 & Hpl1 & ?Hag).
      unfold in_int in Hmd1, Hfd1, Hdir1, Hhw1, Heo1, Hpa1, Hlv1, Hstr1, Hrs1, Hsk21, Her21.
      destruct (Houtk1 Hcl1) as (Hxn1 & Hao01 & Hnao1). pose proof Hcl1 as (Hsz1 & Hmw1 & Hd01).
      pose proof Hrel1 as Hrel1'.
      destruct Hrel1' as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1 &
                          pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
      unfold gz_head in Hhead1. unfold GZ_OFF_STRM, zs_head in Hzs1.
      assert (Hpo1 : exists po1, b_ptr (g_out g1) = Some po1 /\ outp1 = addr po1).
      { destruct Hfields1 as (_ & Hfo & _). exact (Hfo (conj Hsz1 (or_intror Hd01))). }
      destruct Hpo1 as (po1 & Hpo1 & Eoutp1). subst outp1.
      assert (Eo1 : nxt1 = addr po1 + x_next (g_x g1) /\ no1 = addr po1 + s_nout (g_strm g1)
                    /\ ao1 = s_aout (g_strm g1)).
      { destruct Hfields1 as (_ & _ & Hfx & _ & _ & _ & _ & Hfcl & _).
        split; [rewrite (Hfx (conj Hsz1 (or_intror Hd01))); [reflexivity|]; intros Hr; rewrite Hmw1 in Hr;
                unfold GZ_WRITE, GZ_READ in Hr; discriminate|].
        exact (Hfcl Hcl1). }
      destruct Eo1 as (-> & -> & ->).
      zstep. zstep. brf Kao.
      -
        rewrite (proj2 (Z.eqb_neq _ _) Kao). apply evt_done.
        eapply DF; [exact Hci1| exact Hfc1| exact Hcl1| lia].
      -
        rewrite (proj2 (Z.eqb_eq _ _) Kao).
        pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
        pose proof (munch_refl [(file + 8, file + 176)] m1) as MUs.
        pose proof (munch_refl [(file + 8, file + 16); (file + 160, file + 172)] m1) as MUs2.
        pose proof (wmono_refl usegs m1) as WMs.
        zstep. zstep. rewrite ?sx32_wz by lia. zstep. zstep. zstep.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into mo end.
        zstep.
        set (g2 := set_xnext 0 (set_nout 0 (set_aout (g_size g1) g1))).
        assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some g1))))
          by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile1; reflexivity).
        destruct (Lown c st1 m1 mo _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv1) as [Henv2 Hf2].
        { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
          pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
        { exact WMs. }
        { exact Hmi1. }
        assert (Hrel2 : gz_rel usegs addr (fun r => zrd (r && bb1)) zri d_tin d_tout i_tin i_tout dblocks iblocks mo
                          file g2).
        { rewrite Efile1.
          apply (rel_hz (file + 8) (file + 176) m1 mo g1 g2 (addr po1 + x_next (g_x g1)) inp1 (addr po1) start1 skip1
                   ni1 (addr po1 + s_nout (g_strm g1)) ti1 to1 how1 eof1 past1 rst1 (s_aout (g_strm g1))
                   (addr po1) start1 skip1 (addr po1) how1 eof1 past1 rst1 (g_size g1) pad01 pad11 p11 p21);
            try reflexivity.
          - exact Hfields1.
          - exact Hmem1.
          - rewrite <- Efile1. exact Hz1.
          - exact Hdisj1.
          - exact Hrng1.
          - exact MUs.
          - exact WMs.
          - rewrite <- Efile1. lia.
          - rewrite <- Efile1. lia.
          - rewrite <- Efile1. exact Hhead1.
          - rewrite <- Efile1. exact Hzs1.
          - destruct Hfields1 as (Hf1 & Hf2' & _ & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
            split; [exact Hf1|]. split; [exact Hf2'|].
            split; [intros _ _; unfold g2; cbn; lia|].
            split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7|].
            split; [intros _; unfold g2; cbn; split; lia| exact (proj2 Hf8)]. }
        assert (Hci2 : CL g2 st1 mo).
        { exists bb1. split; [| split; [exact Hrz1| split; [exact Hbf1| exact Hba1]]].
          split; [unfold g2; apply (ck_same g g1); [exact Hck1| reflexivity ..]|].
          split; [exact Henv2|].
          split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H)))|].
          split; [exact FR1|].
          split; [exact Efile1|]. split; [exact Efd1|]. split; [exact Emode1|].
          split; [exact Hrel2|].
          split; [apply gz_ok_outreset; exact Hok1|].
          split; [split; [intros Hs0; exfalso; exact (Hsz1 Hs0)| intros Hdd; first [exfalso; apply Hdd; assumption | match goal with H : fresh_ok _ |- _ => exact (proj2 H Hdd) end]]|]. split; [exact Hmsg1|].
          split; [unfold out_ok; intros _; unfold g2; cbn; lia|].
          split; [exact Hain1|].
          exact (user_src_agree m1 mo sp file g2 Hus1
                   ltac:(intros x Hx; apply (MUs2 x); unfold GZ_OFF_STRM in Hx; cbn; split; [lia| split; [lia| exact I]])). }
        apply evt_done. eapply DF; [exact Hci2| exact Hfc1| exact Hcl1| unfold g2; cbn; lia]. }
    pose proof Hci as (bb & Hci' & Hrz & Hbf & Hba).
    pose proof Hci' as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' &
                       Hain' & Hus').
    pose proof Hok' as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    unfold in_int in Hmd', Hfd', Hdir', Hhw', Heo', Hpa', Hlv', Hstr', Hrs', Hsk2', Her2'.
    destruct (Houtk' Hcl) as (Hxn & Hao0 & Hnao).
    pose proof Hcl as (Hsz & Hmw & Hd0).
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    assert (Hpo : exists po, b_ptr (g_out gh) = Some po /\ outp = addr po).
    { destruct Hfields as (_ & Hfo & _). exact (Hfo (conj Hsz (or_intror Hd0))). }
    destruct Hpo as (po & Hpo & Eoutp). subst outp.
    assert (Eo : nxt = addr po + x_next (g_x gh) /\ no = addr po + s_nout (g_strm gh) /\ ao = s_aout (g_strm gh)).
    { destruct Hfields as (_ & _ & Hfx & _ & _ & _ & _ & Hfcl & _).
      split; [rewrite (Hfx (conj Hsz (or_intror Hd0))); [reflexivity|]; intros Hr; rewrite Hmw in Hr;
              unfold GZ_WRITE, GZ_READ in Hr; discriminate|].
      exact (Hfcl Hcl). }
    destruct Eo as (-> & -> & ->).
    assert (Hol1 : zlen (b_data (g_out gh)) = g_size gh).
    { rewrite (Hol' (conj Hsz (or_intror Hd0))). rewrite Hmw. cbn. lia. }
    assert (Hpo_rng : 0 < addr po /\ addr po + g_size gh < 2 ^ 63).
    { assert (Hin : In (addr po, addr po + zlen (b_data (g_out gh))) (gz_fp addr dblocks iblocks gh))
        by (right; apply (in_fp addr _ (po, zlen (b_data (g_out gh)))); apply in_owned_out; [exact Hsz| exact Hpo]).
      pose proof Hrng as Hr. rewrite Forall_forall in Hr. specialize (Hr _ Hin). cbn [fst snd] in Hr. lia. }
    (* the write-out at 0x185b0 (the two ways in), then PW; at Z_NO_FLUSH only with [out] full *)
    assert (WO : forall a0v a2v s3v s8v : word, (flush = Z_NO_FLUSH -> s_aout (g_strm gh) = 0) ->
       implM usegs (mbind WOt K2) st QD
         (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (Z_to_bv 64 (file + 136)) a0v
                  (Z_to_bv 64 (s_aout (g_strm gh))) a2v a3' a4' a5' a6' a7' (gzw flush) s3v
                  (Z_to_bv 64 (-2)) (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                  (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                  s8v s9 s10 s11 t3' t4' t5' t6')
             F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x140)%Z)) fc' None mm (seg_rom usegs))).
    { intros a0v a2v s3v s8v Hao_nf. unfold implM. apply impl_from_evt.
      zstep. zstep. zstep. brf Kxn.
      -
        assert (Exn : x_next (g_x gh) = s_nout (g_strm gh)) by (rewrite ?unsigned_lit_wrap, ?Z.mod_small in Kxn by lia; lia).
        ileave. unfold WOt. rewrite gbind_mbind.
        apply implM_bind with (Q1 := fun r s' ms' => implM usegs (K2 r) s' QD ms'); [| intros r s' ms' Hr; exact Hr].
        remember gfuel as nf eqn:Enf. destruct nf as [|nf].
        { cbn [gz_wloop]. rewrite gunr_munr. apply implM_unr. }
        cbn [gz_wloop]. replace (x_next (g_x gh) <? s_nout (g_strm gh)) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite gret_mret. apply implM_ret_bind.
        cbv beta iota. change (0 =? -1) with false. cbv iota.
        pose proof (PW gh st mm) as HP.
        destruct (s_aout (g_strm gh) =? 0) eqn:Eb; rewrite gret_mret; apply implM_ret;
          (eapply HP; [exact Hci| exact Hfc'| exact Hcl]).
      -
        assert (Hlt : x_next (g_x gh) < s_nout (g_strm gh)) by (rewrite ?unsigned_lit_wrap, ?Z.mod_small in Kxn by lia; lia).
        pose proof Hci as (bbx & (_ & Henvx & _) & _).
        destruct (law_errno_ptr _ _ _ _ _ _ _ Henvx) as [TPx1 TPx2]. pose proof (bv_unsigned_in_range 64 tp) as TPx3. unfold bv_modulus in TPx3. change (2 ^ Z.of_N 64) with 18446744073709551616 in TPx3.
        repeat zstep. br_trap. repeat zstep. br_trap.
        ileave. unfold WOt. rewrite gbind_mbind.
        apply implM_bind with (Q1 := fun r s' ms' => implM usegs (K2 r) s' QD ms'); [| intros r s' ms' Hr; exact Hr].
        eapply implM_bind.
        { eapply (WL gfuel gh (set_xnext (s_nout (g_strm gh)) (set_again 0 gh)) st mm po);
            [exact Hci| exact Hfc'| exact Hcl| exact Hpo| exact Hlt| exact Hao_nf| reflexivity| reflexivity]. }
        intros [g1 r1] st1 ms1 [(Er1 & Eg1 & ra1 & t01 & t11 & t21 & a01 & a11 & a21 & a31 & a41 & a51 & a61 & a71 &
                                 t31 & t41 & t51 & t61 & F1 & fc1 & m1 & Ems & Hfc1 & Hci1) | (Er1 & HQ)].
        2: { (* the write-out failed: -1 back through gz_dloop and gz_comp *)
             cbn [fst snd] in Er1. subst r1.
             repeat (first [ exact HQ
                           | progress change (-1 =? -1) with true
                           | progress cbv beta iota zeta
                           | (rewrite gret_mret; apply implM_ret; apply evt_done)
                           | progress unfold QD
                           | progress unfold KD
                           | progress unfold K2 ]). }
        cbn [fst snd] in Er1, Eg1. subst r1 g1 ms1.
        cbv beta iota. change (0 =? -1) with false. cbv iota.
        pose proof (PW (set_xnext (s_nout (g_strm gh)) (set_again 0 gh)) st1 m1) as HP.
        pose proof Hci1 as (bbq & (_ & _ & _ & _ & Efile1 & _ & _ & Hrel1 & _ & _ & _ & _ & _ & _) & _).
        destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 &
                           ao1 & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & _).
        unfold GZ_OFF_STRM, zs_head in Hzs1.
        assert (Eao1 : ao1 = s_aout (g_strm gh)).
        { destruct Hfields1 as (_ & _ & _ & _ & _ & _ & _ & Hfcl & _). exact (proj2 (Hfcl Hcl)). }
        subst ao1.
        destruct (s_aout (g_strm (set_xnext (s_nout (g_strm gh)) (set_again 0 gh))) =? 0) eqn:Eb; rewrite gret_mret;
          apply implM_ret; zstep; rewrite ?sx32_wz by lia; (eapply HP; [exact Hci1| exact Hfc1| exact Hcl]). }
    unfold implM. apply impl_from_evt.
    zstep. brf Ka.
    - (* avail_out = 0 *)
      ileave. rewrite (proj2 (Z.eqb_eq _ _) Ka). cbn [orb]. apply WO. intros _. exact Ka.
    - zstep. brf Kf0.
      +
        assert (Hfl0 : flush = 0) by (rewrite gzw_unsigned, Z.mod_small in Kf0 by lia; exact Kf0).
        zstep. ileave. rewrite (proj2 (Z.eqb_neq _ _) Ka).
        replace (flush =? Z_NO_FLUSH) with true by (symmetry; apply Z.eqb_eq; unfold Z_NO_FLUSH; exact Hfl0).
        cbn [orb andb negb]. rewrite gret_mret. apply implM_ret_bind.
        eapply DF; [exact Hci| exact Hfc'| exact Hcl| lia].
      + assert (Hfl0 : flush <> 0) by (rewrite gzw_unsigned, Z.mod_small in Kf0 by lia; exact Kf0).
        zstep. zstep. zstep. zstep. brf Kw.
        *
          rewrite (snez_flush4' flush Hfl5), (seqz_prev1' prev ltac:(unfold in_int in Hprev; lia)) in Kw.
          apply lor_b2z_eq0 in Kw. destruct Kw as [Kf4 Kp1]. apply Bool.negb_false_iff in Kf4.
          zstep. ileave. rewrite (proj2 (Z.eqb_neq _ _) Ka).
          replace (flush =? Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; unfold Z_NO_FLUSH; exact Hfl0).
          replace (flush =? Z_FINISH) with true by (symmetry; exact Kf4).
          replace (prev =? Z_STREAM_END) with false by (symmetry; exact Kp1).
          cbn [orb andb negb]. rewrite gret_mret. apply implM_ret_bind.
          eapply DF; [exact Hci| exact Hfc'| exact Hcl| lia].
        *
          rewrite (snez_flush4' flush Hfl5), (seqz_prev1' prev ltac:(unfold in_int in Hprev; lia)) in Kw.
          apply lor_b2z_ne0 in Kw.
          ileave. rewrite (proj2 (Z.eqb_neq _ _) Ka).
          replace (flush =? Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; unfold Z_NO_FLUSH; exact Hfl0).
          replace (negb (flush =? Z_FINISH) || (prev =? Z_STREAM_END)) with true by (symmetry; exact Kw).
          cbn [orb andb negb]. apply WO. intros E. exfalso. exact (Hfl0 E). }
  (* the loop's entry at 0x172e4, on a compressing handle *)
  assert (ENTRY : forall g1 st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' s6' s7' s8'
                               t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     CL g1 st mm -> frm0 fc' -> comp_live g1 ->
     implM usegs (gbind gops (gz_dloop gops gfuel gfuel g1 flush Z_OK) KD) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (Z_to_bv 64 (file + 136)) a0' a1' a2' a3'
                a4' a5' a6' a7' (gzw flush) s3' s4' s5' s6' s7' s8' s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x108)%Z)) fc' None mm (seg_rom usegs))).
  { intros g1 st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' s6' s7' s8' t3' t4' t5' t6' F' fc'
           Hci Hfc' Hcl.
    pose proof Hci as (bb & Hci' & Hrz & Hbf & Hba).
    pose proof Hci' as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' &
                       Hain' & Hus').
    pose proof Hok' as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    destruct (Houtk' Hcl) as (Hxn & Hao0 & Hnao). pose proof Hcl as (Hsz & Hmw & Hd0).
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    assert (Eao : ao = s_aout (g_strm g1)).
    { destruct Hfields as (_ & _ & _ & _ & _ & _ & _ & Hfcl & _). exact (proj2 (Hfcl Hcl)). }
    subst ao.
    rewrite gbind_mbind.
    apply implM_bind with (Q1 := QD); [| intros r s' ms' Hr; exact Hr].
    unfold implM. apply impl_from_evt.
    zstep. zstep. zstep. rewrite ?sx32_wz by lia. zstep. zstep. zstep. zstep. zstep.
    ileave.
    replace (Z_to_bv 64 0) with (gzw Z_OK) by (rewrite gzw_wz; reflexivity).
    eapply DL; [exact Hci| exact Hfc'| exact Hcl| unfold in_int, Z_OK; lia]. }
  assert (BODY : forall gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2' t3' t4' t5' t6' : word)
                        (F' : bvmap 5 word) (fc' : bv 32),
     CI gh st mm -> frm0 fc' -> g_size gh <> 0 ->
     implM usegs (K (gh, 0)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) s2' a0' a1' a2' a3'
                a4' a5' a6' a7' (gzw flush) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x54)%Z)) fc' None mm (seg_rom usegs))).
  { intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2' t3' t4' t5' t6' F' fc' Hci Hfc' Hsz.
    pose proof Hci as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' & Hain' & Hus').
    pose proof Hok' as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    unfold in_int in Hmd', Hfd', Hdir', Hhw', Heo', Hpa', Hlv', Hstr', Hrs', Hsk2', Her2'.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    cbv beta iota delta [K]. change (0 =? -1) with false. cbv beta iota.
    unfold implM. apply impl_from_evt.
    zstep. rewrite sx32_wz by lia. zstep. zstep. brf Kd.
    -
      assert (Hd0 : g_direct gh = 0) by (first [exact Kd| apply (mod64_int_eq_l _ 0 Kd); lia]).
      assert (Erst : rst = g_reset gh).
      { destruct Hfields as (_ & _ & _ & _ & Hfrs & _). apply Hfrs. rewrite Emode'. unfold GZ_WRITE, GZ_READ. discriminate. }
      subst rst.
      assert (Hcl : comp_live gh) by (split; [exact Hsz| split; [exact Emode'| exact Hd0]]).
      ileave. rewrite (proj2 (Z.eqb_eq _ _) Hd0). cbn [negb]. rewrite gbind_mbind.
      unfold implM. apply impl_from_evt.
      zstep. rewrite ?sx32_wz by lia. zstep. brf Kr.
      +
        assert (Hr0 : g_reset gh = 0)
          by (first [exact Kr| apply (mod64_int_eq_l _ 0 Kr); lia| rewrite unsigned_lit_wrap in Kr;
                     apply (mod64_int_eq_l _ 0 Kr); lia]).
        ileave. rewrite (proj2 (Z.eqb_eq _ _) Hr0). cbn [negb]. rewrite gret_mret. apply implM_ret_bind.
        cbv beta iota.
        eapply ENTRY; [| exact Hfc'| exact Hcl].
        exists true. split; [| split; [exact Hr0| split; [intros _; reflexivity| intros E; discriminate E]]].
        eapply cinv_u8_mono; [exact Hci|]. intros S d0 Hz0. cbv beta in Hz0 |- *. rewrite andb_true_r. exact Hz0.
      +
        assert (Hr0 : g_reset gh <> 0) by (intros E; apply Kr; rewrite E; reflexivity).
        zstep. rewrite ?sx32_wz by lia. zstep. zstep. brf Ka.
        *
          assert (Hof : s_ain (g_strm gh) = 0 /\ flush = 0).
          { rewrite gzw_unsigned, Z.mod_small in Ka by lia.
            apply (lor_eq0_nonneg (s_ain (g_strm gh)) flush ltac:(lia) ltac:(lia)) in Ka. exact Ka. }
          destruct Hof as [Ha0 Hfl0].
          ileave. rewrite (proj2 (Z.eqb_neq _ _) Hr0). cbn [negb].
          rewrite (proj2 (Z.eqb_eq _ _) Ha0).
          replace (flush =? Z_NO_FLUSH) with true by (symmetry; apply Z.eqb_eq; unfold Z_NO_FLUSH; exact Hfl0).
          cbn [andb]. rewrite gret_mret. apply implM_ret_bind. cbv beta iota.
          rewrite gret_mret. apply implM_ret. zstep. zstep.
          apply (EPI (fun r => r) gh st mm 0); [exact Hci| exact Hfc'| left; reflexivity| intros _; exact Ha0| intros _ mq Sq dq Hq; exact Hq| intros C; discriminate C| intros C; discriminate C| intros C; discriminate C| intros C; discriminate C].
        * (* input pending or a flush: deflateReset (a new member), reset = 0, then the loop *)
          assert (Hna : ~ (s_ain (g_strm gh) = 0 /\ flush = 0)).
          { intros [E1 E2]. apply Ka. rewrite gzw_unsigned, Z.mod_small by lia. rewrite E1, E2. reflexivity. }
          assert (Hpi : exists pi, b_ptr (g_in gh) = Some pi /\ inp = addr pi).
          { destruct Hfields as (Hfi & _). exact (Hfi Hsz). }
          destruct Hpi as (pi & Hpi & Einp). subst inp.
          assert (Hpo : exists po, b_ptr (g_out gh) = Some po /\ outp = addr po).
          { destruct Hfields as (_ & Hfo & _). exact (Hfo (conj Hsz (or_intror Hd0))). }
          destruct Hpo as (po & Hpo & Eoutp). subst outp.
          assert (Eo : no = addr po + s_nout (g_strm gh) /\ ao = s_aout (g_strm gh)).
          { destruct Hfields as (_ & _ & _ & _ & _ & _ & _ & Hfcl & _). exact (Hfcl Hcl). }
          destruct Eo as (-> & ->).
          assert (Hol1 : zlen (b_data (g_out gh)) = g_size gh).
          { rewrite (Hol' (conj Hsz (or_intror Hd0))). rewrite Emode'. cbn. lia. }
          ileave. rewrite (proj2 (Z.eqb_neq _ _) Hr0). cbn [negb].
          replace ((s_ain (g_strm gh) =? 0) && (flush =? Z_NO_FLUSH)) with false
            by (symmetry; apply andb_false_iff; destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [E|E];
                [right; apply Z.eqb_neq; unfold Z_NO_FLUSH; intros E2; exact (Hna (conj E E2))|
                 left; apply Z.eqb_neq; exact E]).
          cbv iota.
          match goal with |- implM _ (mbind _ ?k) _ _ _ => set (K3 := k) end.
          destruct (s_z (g_strm gh)) as [|d|i] eqn:Ez;
            [rewrite gunr_munr; apply implM_bind with (Q1 := fun _ _ _ => False); [apply implM_unr| intros ? ? ? []]| |
             rewrite gunr_munr; apply implM_bind with (Q1 := fun _ _ _ => False); [apply implM_unr| intros ? ? ? []]].
          pose proof Hz as Hz'. unfold gz_zstate in Hz'. rewrite Ez in Hz'. destruct Hz' as (Hzr & Eti & Eto).
          subst ti to.
          apply implM_bind with (Q1 := fun r s' ms' => implM usegs (K3 r) s' Q ms'); [| intros r s' ms' Hr; exact Hr].
          match goal with |- implM _ _ _ ?P _ => set (Pq := P) end.
          unfold implM. apply impl_from_evt. zstep. zstep. ileave.
          lazymatch goal with
          | |- implM ?sg ?G ?s ?Q ?ms =>
              let e := constr:(gd_reset gops d) in
              let G' := eval pattern e in G in
              lazymatch G' with ?k _ => refine (implM_pure e k s Q ms _) end
          end.
          rewrite <- (gret_mret _ (gd_reset gops d)).
          eapply implM_bind.
          { eapply (Hdreset (owned dblocks iblocks (Some gh)) (addr (g_self gh) + GZ_OFF_STRM) ni (s_ain (g_strm gh))
                      (d_tin d) (addr po + s_nout (g_strm gh)) (s_aout (g_strm gh)) (d_tout d) d (gz_live gh) p1 p2
                      (zkeep gh (addr pi) (addr po) (zlen (b_data (g_out gh))))).
            - pose proof (zkeep_disj gh pi po d (zlen (b_data (g_out gh))) (zlen (b_data (g_out gh))) Hsz Hpi Hpo Ez Hdisj
                            ltac:(lia) ltac:(lia) ltac:(lia)) as HD.
              unfold dstate_fp. exact (disj_all_drop2 _ _ _ _ HD).
            - pose proof (owned_in_live gh pi po d (zlen (b_data (g_out gh))) (zlen (b_data (g_out gh))) Hsz Hpi Hpo Ez
                            ltac:(lia) ltac:(lia) ltac:(lia)) as HO.
              exact (owned_in_drop2 _ _ _ _ HO).
            - exact Henv'.
            - split; [rewrite <- Efile; exact Hzs|]. split; [reflexivity|]. split; [reflexivity|].
              split; [rewrite <- Efile; exact Hzr|]. split; [rewrite <- Efile; reflexivity|].
              apply kx_off_owned. apply zkeep_owned; [exact Hsz| exact Hpi| exact Hpo| lia].
            - rewrite sp_minus by lia. lia.
            - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
              rewrite Z.mod_add by lia. exact Hsp.
            - exact Hfc'. }
          intros d' st1 ms1 Hpost1.
          destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                              F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
          subst ms1. destruct HR1 as (Ea0 & Ed & Eti' & Eto' & (p1' & p2' & Hzs1) & Hzr1).
          replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x104)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x104)%Z)) by (apply bv_eq; vm_compute; reflexivity).
          cbv beta. rewrite gret_mret. apply implM_ret.
          assert (Habove1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> m1 x = mm x).
          { intros x Hx. apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
          assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -80)
                          [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { apply (rw_cells_agree usegs mm m1 _ _ FR'). intros x Hx. cbn in Hx.
            apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
          assert (Hus_ag : forall bs off, s_src (g_strm gh) = SrcUser bs off -> s_ain (g_strm gh) <> 0 ->
                    forall ua, ni = ua + off -> 0 < ua -> agree_on mm m1 ua (zlen bs)).
          { intros bs off Esrc Ha' ua Eni Hua.
            pose proof Hmem as (_ & _ & Husr & _ & _). specialize (Husr Ha'). rewrite Esrc in Husr.
            destruct Husr as (ua0 & Eni0 & _ & _ & Hua0 & Hub0 & Ho0 & Hob0).
            apply (user_keep_premise mm m1 sp file gh Hus' Habove1 bs off ua Esrc Ha' Hua); [lia|].
            rewrite <- Eni. exact (rw_cells_prefix usegs _ _ [C8 (Z_to_bv 64 ni)] _ Hzs). }
          assert (Hrel1 : gz_rel usegs addr (fun _ : bool => zrd true) zri d_tin d_tout i_tin i_tout dblocks iblocks m1
                            file (set_z (ZDef d') gh)).
          { rewrite Efile.
            apply (rel_setz mm m1 gh d d' pi po nxt (addr pi) (addr po) start skip ni (addr po + s_nout (g_strm gh)) how
                     eof past (g_reset gh) (s_aout (g_strm gh)) pad0 pad1 p1' p2' Hcl Hpi Hpo Ez).
            - rewrite <- Efile. exact Hhead.
            - exact Hfields.
            - exact Hmem.
            - exact Hdisj.
            - exact Hrng.
            - exact Hkp1.
            - exact Hus_ag.
            - exact Ed.
            - rewrite Eti', Eto'. exact Hzs1.
            - exact Hzr1. }
          pose proof Hrel1 as Hrel1'.
          destruct Hrel1' as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 &
                              ao1 & pad01 & pad11 & p11 & p21 & Hhead_w & Hzs_w & Hfields_w & Hmem_w & Hz_w & Hdisj_w &
                              Hrng_w).
          unfold gz_head in Hhead_w. unfold GZ_OFF_STRM, zs_head in Hzs_w.
          rewrite <- Efile in Hzs1. unfold GZ_OFF_STRM, zs_head in Hzs1.
          pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
          pose proof (munch_refl [(file + 104, file + 108)] m1) as MUs. pose proof (wmono_refl usegs m1) as WMs.
          zstep.
          set (g' := set_reset 0 (set_z (ZDef d') gh)).
          assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
            by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
          destruct (Lown c st1 m1 m0 _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv1) as [Henv2 Hf2].
          { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
            pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
          { exact WMs. }
          { exact Hmi1. }
          assert (Hrel2 : gz_rel usegs addr (fun r => zrd (r && true)) zri d_tin d_tout i_tin i_tout dblocks iblocks m0
                            file g').
          { rewrite Efile.
            apply (rel_hz (file + 104) (file + 108) m1 m0 (set_z (ZDef d') gh) g' nxt1 inp1 outp1 start1 skip1 ni1 no1
                     ti1 to1 how1 eof1 past1 rst1 ao1 nxt1 start1 skip1 no1 how1 eof1 past1 0 ao1 pad01 pad11 p11 p21);
              try reflexivity.
            - exact Hfields_w.
            - exact Hmem_w.
            -
              change (addr (g_self (set_z (ZDef d') gh))) with (addr (g_self gh)). rewrite <- Efile.
              unfold gz_zstate in Hz_w |- *. unfold g'.
              rewrite (gz_live_write (set_reset 0 (set_z (ZDef d') gh)) Emode').
              cbn [set_reset set_z set_strm g_strm s_z g_reset] in Hz_w |- *.
              exact Hz_w.
            - exact Hdisj_w.
            - exact Hrng_w.
            - exact MUs.
            - exact WMs.
            - change (addr (g_self (set_z (ZDef d') gh))) with (addr (g_self gh)). rewrite <- Efile. lia.
            - change (addr (g_self (set_z (ZDef d') gh))) with (addr (g_self gh)). rewrite <- Efile. lia.
            - change (addr (g_self (set_z (ZDef d') gh))) with (addr (g_self gh)). rewrite <- Efile. exact Hhead_w.
            - change (addr (g_self (set_z (ZDef d') gh))) with (addr (g_self gh)). rewrite <- Efile. exact Hzs_w.
            - destruct Hfields_w as (Hf1 & Hf2' & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
              split; [exact Hf1|]. split; [exact Hf2'|]. split; [exact Hf3|]. split; [exact Hf4|].
              split; [intros _; split; [reflexivity| destruct (Hf5 ltac:(cbn [set_z set_strm g_mode]; rewrite Emode';
                                                                     unfold GZ_WRITE, GZ_READ; discriminate)) as [_ Ep]; exact Ep]|].
              split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
          assert (Hci2 : CL g' st1 m0).
          { exists true. split; [| split; [reflexivity| split; [intros _; reflexivity| intros E; discriminate E]]].
            split; [unfold g'; apply (ck_same g gh); [exact Hck'| reflexivity ..]|].
            split; [unfold g'; rewrite owned_reset, (owned_setz gh d d' Ez Ed); exact Henv2|].
            split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Ltrans _ _ _ _ _ _ _ _ _
                             (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))
                             (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))))|].
            split; [exact FR1|].
            split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
            split; [exact Hrel2|]. split; [apply gz_ok_reset; [exact Hok'| unfold in_int; lia]|].
            split; [split; [intros Hs0; exfalso; exact (Hsz Hs0)| intros Hdd; first [exfalso; apply Hdd; assumption | match goal with H : fresh_ok _ |- _ => exact (proj2 H Hdd) end]]|]. split; [exact Hmsg'|].
            split; [exact Houtk'|]. split; [exact Hain'|].
            apply (user_src_cell mm m0 sp file g' (Z_to_bv 64 ni) Hus').
            - pose proof (rw_cells_bytes_at usegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
              apply bytes_at_app in Hb. exact (proj1 Hb).
            - pose proof (rw_cells_bytes_at usegs _ _ _ Hzs1) as Hb. cbn [cells_bytes cbytes] in Hb.
              apply bytes_at_app in Hb. exact (proj1 Hb). }
          apply evt_done. unfold Pq. cbv beta delta [K3]. cbv iota.
          eapply ENTRY; [exact Hci2| exact Hfc1| exact Hcl].
    -
      assert (Hdn : g_direct gh <> 0) by (intro E; apply Kd; rewrite E; reflexivity).
      ileave. rewrite (proj2 (Z.eqb_neq _ _) Hdn).
      unfold implM. apply impl_from_evt.
      zstep. rewrite sx32_wz by lia. zstep. brf Ka.
      +
        assert (Ha0 : s_ain (g_strm gh) = 0) by (first [exact Ka| apply (mod64_int_eq_l _ 0 Ka); lia]).
        ileave. remember gfuel as nf eqn:Enf. destruct nf as [|n].
        { cbn [gz_direct_loop]. rewrite gunr_munr. apply implM_unr. }
        cbn [gz_direct_loop]. rewrite Ha0. change (0 =? 0) with true. cbv beta iota.
        rewrite gret_mret. apply implM_ret.
        zstep. zstep.
        apply (EPI (fun r => r) gh st mm 0); [exact Hci| exact Hfc'| left; reflexivity| intros _; exact Ha0| intros _ mq Sq dq Hq; exact Hq| intros C; discriminate C| intros C; discriminate C| intros C; discriminate C| intros C; discriminate C].
      + assert (Ha : s_ain (g_strm gh) <> 0) by (first [exact Ka| intro E; apply Ka; rewrite E; reflexivity]).
        pose proof Hci as (_ & Henvx & _).
        destruct (law_errno_ptr _ _ _ _ _ _ _ Henvx) as [TPx1 TPx2].
        pose proof (bv_unsigned_in_range 64 tp) as TPx3. unfold bv_modulus in TPx3.
        change (2 ^ Z.of_N 64) with 18446744073709551616 in TPx3.
        repeat zstep. br_trap. repeat zstep. br_trap. zstep. zstep. zstep.
        ileave. eapply DIRL; [exact Hci| exact Hfc'| exact Hsz| exact Hdn| exact Ha|].
        pose proof (rw_cells_bytes_at usegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
        apply bytes_at_app in Hb. exact (proj1 Hb). }
  (*       the body on a failed handle whose stream a Z_FINISH call finished ([gz_comp_stmtEf]): compressing, no reset
     pending, nothing pending; straight into the loop with the stream's live flag [bf] *)
  assert (BODY0 : forall (bf : bool) gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2' t3' t4' t5' t6' : word)
                         (F' : bvmap 5 word) (fc' : bv 32),
     cinv_u8 (fun r => r && bf) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 c s m lo file g gh st mm -> frm0 fc' ->
     g_size gh <> 0 -> g_direct gh = 0 -> g_reset gh = 0 -> flush = Z_FINISH -> s_ain (g_strm gh) = 0 ->
     implM usegs (K (gh, 0)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) s2' a0' a1' a2' a3'
                a4' a5' a6' a7' (gzw flush) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x54)%Z)) fc' None mm (seg_rom usegs))).
  { intros bf gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2' t3' t4' t5' t6' F' fc' Hci Hfc' Hsz Hd0 Hr0
           Ef Ea.
    pose proof Hci as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' & Hain' & Hus').
    pose proof Hok' as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    unfold in_int in Hmd', Hfd', Hdir', Hhw', Heo', Hpa', Hlv', Hstr', Hrs', Hsk2', Her2'.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    cbv beta iota delta [K]. change (0 =? -1) with false. cbv beta iota.
    unfold implM. apply impl_from_evt.
    (* S6, MU: [addi s1,s0,136] sits before the direct test here (the plain code has it after the reset load) *)
    zstep. rewrite sx32_wz by lia. zstep. zstep. brf Kd.
    - assert (Erst : rst = g_reset gh).
      { destruct Hfields as (_ & _ & _ & _ & Hfrs & _). apply Hfrs. rewrite Emode'. unfold GZ_WRITE, GZ_READ. discriminate. }
      subst rst.
      assert (Hcl : comp_live gh) by (split; [exact Hsz| split; [exact Emode'| exact Hd0]]).
      ileave. rewrite (proj2 (Z.eqb_eq _ _) Hd0). cbn [negb]. rewrite gbind_mbind.
      unfold implM. apply impl_from_evt.
      zstep. rewrite ?sx32_wz by lia. zstep. brf Kr.
      + ileave. rewrite (proj2 (Z.eqb_eq _ _) Hr0). cbn [negb]. rewrite gret_mret. apply implM_ret_bind.
        cbv beta iota.
        eapply ENTRY; [| exact Hfc'| exact Hcl].
        exists bf. split; [exact Hci| split; [exact Hr0| split; [intros N; exfalso; exact (N Ef)| intros _; exact Ea]]].
      + exfalso. apply Kr. rewrite Hr0. reflexivity.
    - exfalso. apply Kd. rewrite Hd0. reflexivity. }
  (* the prologue: the frame, the size test *)
  pose proof Hrel as Hrel0. rewrite Hfile in Hrel0.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. clear Hzs Hfields Hmem Hz.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as HAal. rewrite <- Hfile in HAal.
  pose proof (Hcstk CWrite). carve_frame 80%nat Hst.
  lazymatch goal with FR : rw_cells _ _ _ [CB 80 ?jk] |- _ =>
    apply (rw_cells_split_CB usegs _ _ [] 80 jk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity];
    cbn [mk_CB_cells app] in FR
  end.
  unfold implM. apply impl_from_evt.
  do 11 zstep. zstep. zstep. zstep. br_trap. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into mP end.
  (* gz_comp's frame and the handle, after the pushes *)
  assert (HenvP : forall O, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m mP -> wmono usegs m mP ->
                  mem_inv usegs mP -> env c s mP O (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo).
  { intros O HO HMU HWM HMI. eapply (Lpush c s m mP O sp _ tp lo HO); [rewrite sp_minus by lia; lia| |exact HWM| exact HMI].
    eapply munch_weaken; [| exact HMU]. intros x Hx. destruct Hx as [Hx1 _]. split; [exact Hx1| exact I]. }
  (* S6, MU: the memory after the prologue is [mP] (UGzComp's name; the plain text's m0) *)
  assert (Hrel1 : gz_rel usegs addr (fun r => zrd (r && bz0)) zri d_tin d_tout i_tin i_tout dblocks iblocks mP
                    (addr (g_self g)) g).
  { apply (gz_rel_keep m mP g); [exact Hrel0| lia| |].
    - eapply disj_all_keeps; [exact MU| exact WM|]. unfold gz_fp. refine (Forall_impl _ _ Hss_all).
      intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I].
    - rewrite <- Hfile. apply (user_keep_premise m mP sp file g Huser). intros x Hx. apply MU. cbn. split; [lia| exact I]. }
  assert (Hus1 : user_src usegs mP sp file g).
  { apply (user_src_agree m mP sp file g Huser). intros x Hx. apply MU. cbn. unfold GZ_OFF_STRM in Hx. split; [lia| exact I]. }
  destruct Hb0 as [Eb0| (Ef0 & Ea00 & Hsz00 & Hd00 & Hr00)].
  2:{ (*       a failed handle whose stream a Z_FINISH call finished: the body, straight into the loop *)
      rewrite sx32_wz by lia. brf Ksz.
      - ileave. rewrite (proj2 (Z.eqb_neq _ _) Hsz00). rewrite gbind_mbind, gret_mret. apply implM_ret_bind.
        eapply (BODY0 bz0); [| exact Hfc| exact Hsz00| exact Hd00| exact Hr00| exact Ef0| exact Ea00].
        split; [apply ck_refl|].
        split; [exact (HenvP _ Henv MU WM Hmi)|].
        split; [exact (Lloc c s m mP sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))|].
        split; [first [exact FR| eexists; exact FR| eexists; exact (rw_cells_c8_cb8 usegs _ _ [] _ _ FR)]|].
        split; [exact Hfile|]. split; [reflexivity|]. split; [exact Hmode|].
        split; [rewrite Hfile; exact Hrel1|]. split; [exact Hgok|]. split; [exact Hfresh|]. split; [exact Hmsgok|].
        split; [exact Houtok|].
        split; [exact Hain31| exact Hus1].
      - exfalso. apply Hsz00. first [exact Ksz | (apply (mod64_int_eq_l _ 0 Ksz); lia)]. }
  subst bz0.
  assert (Hrel1' : gz_rel usegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks mP (addr (g_self g)) g).
  { apply (rel_fl_mono (fun r => r && true) (fun r => r)); [exact Hrel1|]. intros S d Hq. cbv beta in Hq |- *.
    rewrite andb_true_r in Hq. exact Hq. }
  clear Hrel1. rename Hrel1' into Hrel1.
  rewrite sx32_wz by lia. brf Ksz.
  -
    assert (Hsz : g_size g <> 0) by (intro E; apply Ksz; rewrite E; reflexivity).
    ileave. rewrite (proj2 (Z.eqb_neq _ _) Hsz). rewrite gbind_mbind, gret_mret. apply implM_ret_bind.
    eapply BODY; [| exact Hfc| exact Hsz].
    split; [apply ck_refl|].
    split; [exact (HenvP _ Henv MU WM Hmi)|].
    split; [exact (Lloc c s m mP sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))|].
    split; [first [exact FR| eexists; exact FR| eexists; exact (rw_cells_c8_cb8 usegs _ _ [] _ _ FR)]|].
    split; [exact Hfile|]. split; [reflexivity|]. split; [exact Hmode|].
    split; [rewrite Hfile; exact Hrel1|]. split; [exact Hgok|]. split; [exact Hfresh|]. split; [exact Hmsgok|]. split; [exact Houtok|].
    split; [exact Hain31| exact Hus1].
  -
    destruct (proj1 Hfresh Ksz) as (Hain0 & Hz0).
    assert (Hout0 : g_direct g <> 0 -> b_ptr (g_out g) = None) by (intros Hd; exact (proj1 (proj2 Hfresh Hd))).
    ileave. rewrite (proj2 (Z.eqb_eq (g_size g) 0) Ksz). rewrite gbind_mbind.
    unfold implM. apply impl_from_evt.
    zstep. zstep.
    ileave. eapply implM_bind.
    { eapply (gz_init_stmtE_of usegs gops gret_mret gbind_mbind gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                dblocks iblocks env frame Hinit g file Ksz Hmode Hain0 Hz0 Hout0 Hmsgok).
      - exact (HenvP _ Henv MU WM Hmi).
      - split; [| reflexivity]. split; [split; [exact Hfile| rewrite Hfile; exact Hrel1]| exact Hok].
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc. }
    intros [g0 r0] st0 ms0 Hpost.
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                       F0 & fc0 & m1 & Ems & Hfc0 & Henv1 & Hfr1 & Hkp1 & HR1).
    subst ms0. cbn [fst snd] in Henv1, HR1.
    destruct HR1 as (([[Ea0 Hgzf1] [Hfresh1 [Hmsg1 Houtk1]]] & Hr0 & Efd0 & Emode0 & Eain0 & Epos0 & Eseek0 & Eskip0
                     & Esrc0 & Edir0 & Esw0) & Herr1).
    subst b0.
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x4c)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x4c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -80)
                    [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs mP m1 _ _ FR). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
    pose proof Hgzf1 as [[Hfile1 Hrel1'] Hok1]. destruct (Hok1 g0 eq_refl) as [Hgok1 _].
    assert (Hci1 : CI g0 st0 m1).
    { split; [apply (ck_ain0 g g0 Ksz Epos0 Eseek0 Eskip0 Edir0 Esrc0 Esw0); [rewrite Eain0; exact Hain0| lia]|].
      split; [exact Henv1|].
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lloc c s m mP sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))
                       (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)))|].
      split; [exact FR1|].
      split; [exact Hfile1|]. split; [exact Efd0|]. split; [rewrite Emode0; exact Hmode|].
      split; [exact Hrel1'|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1|]. split; [exact Houtk1|].
      split; [rewrite Eain0; lia|].
      intros bs off ua _ Ha. exfalso. apply Ha. rewrite Eain0. exact Hain0. }
    destruct Hr0 as [[-> Hsz0] | ->].
    +
      unfold implM. apply impl_from_evt.
      zstep. zstep. first [if_lit | idtac].
      ileave. eapply BODY; [exact Hci1| exact Hfc0| exact Hsz0].
    +
      change (K (g0, -1)) with (gret gops (g0, -1)). rewrite gret_mret. apply implM_ret.
      zstep. zstep. first [if_lit | idtac].
      apply (EPI (fun r => r) g0 st0 m1 (-1));
        [exact Hci1| exact Hfc0| right; reflexivity| intros C; discriminate C| intros C; discriminate C
        | intros _; exact (proj1 (Herr1 eq_refl))| intros _; left; intros ? ? ? Hq; exact Hq
        | intros _ _ Hsz; exfalso; exact (Hsz Ksz)
        | intros _; right; exact (proj2 (Herr1 eq_refl))].
Qed.

(** gz_comp_stmtE1 (               15:11Z YES, form (a)): gz_comp_stmtE with the avail_in bound; gz_comp_okE
    follows by [gz_comp_stmtE1_E]. *)
Theorem gz_comp_okE1 :
  gz_comp_stmtE1 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok wr_refused.
Proof.
  unfold gz_comp_stmtE1. intros g file flush Hfl Hmode Hfresh Hmsgok Houtok Hain31.
  pose proof (gz_comp_okE_gen true g file flush (or_introl eq_refl) Hfl Hmode Hfresh Hmsgok Houtok Hain31) as H.
  unfold gz_contract, call_contract in H |- *.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv ([[[Hfile Hrel] Hok] Ha0] & Ha1 & Hwr & Huser) Hlo Hsp Hfc.
  apply H; [exact Henv| | exact Hlo| exact Hsp| exact Hfc].
  split; [| exact (conj Ha1 (conj Hwr Huser))].
  split; [| exact Ha0]. split; [| exact Hok]. split; [exact Hfile|].
  apply (rel_fl_mono (fun r => r) (fun r => r && true)); [exact Hrel|].
  intros S d Hq. cbv beta in Hq |- *. rewrite andb_true_r. exact Hq.
Qed.

Theorem gz_comp_okE :
  gz_comp_stmtE usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok wr_refused.
Proof. apply gz_comp_stmtE1_E. exact gz_comp_okE1. Qed.

(** gz_comp at Z_FINISH on a failed write's handle (    ): the entry flag is false only for a finished stream with no
    reset pending (then it has buffers and compresses: [fresh_ok]); otherwise [gzf_e]'s relation is [gzf]'s. *)
Theorem gz_comp_okEf :
  gz_comp_stmtEf usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof.
  unfold gz_comp_stmtEf. intros g file Hmode Hfresh Hmsgok Houtok Ha0.
  unfold gz_contract, call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv ([[Hfile Hrel0] Hok] & Ea0 & Ea1 & Hwr) Hlo Hsp Hfc.
  (*       gzf_e is at gz_rel_e; nothing is pending, so the handle is not stale *)
  pose proof (GzStale.gz_rel_e_long _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel0 (GzStale.in_short_ain0 g Ha0)) as Hrel.
  clear Hrel0.
  assert (HB : exists b0, (b0 = true \/ (Z_FINISH = Z_FINISH /\ s_ain (g_strm g) = 0 /\ g_size g <> 0
                                         /\ g_direct g = 0 /\ g_reset g = 0))
                          /\ gz_rel usegs addr (fun r => zrd (r && b0)) zri d_tin d_tout i_tin i_tout dblocks iblocks
                               m file g).
  { pose proof Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                        p1 & p2 & _ & _ & _ & _ & Hz & _).
    unfold gz_zstate in Hz.
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - exists true. split; [left; reflexivity|].
      apply (gz_rel_zrd_at _ _ m file g Hrel). intros d' Ed. rewrite Ez in Ed. discriminate Ed.
    - destruct Hz as ((b & Hzb) & _ & _).
      destruct (gz_live g) eqn:El; destruct b.
      + exists true. split; [left; reflexivity|].
        apply (gz_rel_zrd_at _ _ m file g Hrel). intros d' Ed _. rewrite Ez in Ed. injection Ed as <-.
        rewrite El. exact Hzb.
      + exists false. split.
        * right. split; [reflexivity|]. split; [exact Ha0|].
          split; [intros E0; rewrite (proj2 (proj1 Hfresh E0)) in Ez; discriminate Ez|].
          split; [destruct (Z.eq_dec (g_direct g) 0) as [E| N];
                  [exact E| rewrite (proj2 (proj2 Hfresh N)) in Ez; discriminate Ez]|].
          rewrite (gz_live_write g Hmode) in El. apply Z.eqb_eq in El. exact El.
        * apply (gz_rel_zrd_at _ _ m file g Hrel). intros d' Ed _. rewrite Ez in Ed. injection Ed as <-.
          rewrite El. exact Hzb.
      + exists true. split; [left; reflexivity|].
        apply (gz_rel_zrd_at _ _ m file g Hrel). intros d' Ed _. rewrite Ez in Ed. injection Ed as <-.
        rewrite El. exact (Hzrd_weak _ _ _ Hzb).
      + exists true. split; [left; reflexivity|].
        apply (gz_rel_zrd_at _ _ m file g Hrel). intros d' Ed _. rewrite Ez in Ed. injection Ed as <-.
        rewrite El. exact Hzb.
    - exists true. split; [left; reflexivity|].
      apply (gz_rel_zrd_at _ _ m file g Hrel). intros d' Ed. rewrite Ez in Ed. discriminate Ed. }
  destruct HB as (b0 & Hb0 & Hrel0).
  assert (HflF : 0 <= Z_FINISH <= Z_BLOCK) by (unfold Z_FINISH, Z_BLOCK; lia).
  assert (Hain : s_ain (g_strm g) < 2 ^ 31) by lia.
  pose proof (gz_comp_okE_gen b0 g file Z_FINISH Hb0 HflF Hmode Hfresh Hmsgok Houtok Hain) as H.
  unfold gz_contract, call_contract in H.
  (*       the general form's last line (stale_ok, at Z_NO_FLUSH) is not part of this statement *)
  eapply implM_mono.
  { apply H; [exact Henv| | exact Hlo| exact Hsp| exact Hfc].
    split; [split; [split; [split; [exact Hfile| exact Hrel0]| exact Hok]| exact Ea0]|].
    split; [exact Ea1|]. split; [exact Hwr|].
    intros bs off ua _ Hn. exfalso. exact (Hn Ha0). }
  intros r s' ms' Hp. unfold gz_post in *.
  destruct Hp as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & Hp).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17.
  destruct Hp as (E & H1 & H2 & H3 & H4 & H5).
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  destruct H5 as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & _).
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|]. split; [exact P5|].
  split; [exact P6|]. split; [exact P7|]. split; [exact P8|]. split; [exact P9|]. split; [exact P10| exact P11].
Qed.

(** **       gz_comp at Z_FINISH on a stale handle (gz_write's failure arm; gzclose_w's call after a failed large
    gzfwrite). The first act is the write gz_comp failed on, which lps refuses again ([stale_ok]): in deflate mode the
    write-out of [x.next .. next_out] from [out], in direct mode the write of [next_in]'s bytes. -1 comes back
    through gz_error and the epilogue; the stale bytes are never compressed. *)
Section Stale.
Hypothesis Hwrite_r : write_spec_r usegs gops gzio_callee_pc_u cstack_of addr env frame wr_ok wr_refused errno_at.
(** A short source's read picks: any byte list of the asked length answers [gfresh] (GzSt's angelic pick; the
    machine's bytes at next_in are the ones chosen). *)
Hypothesis Hpick : forall (p : ptr) (n : Z) (s : St) (Q : list Z -> St -> machine_state -> Prop) (ms : machine_state)
  (bs : list Z), zlen bs = n -> Forall (fun c => 0 <= c < 256) bs -> Q bs s ms -> implM usegs (gfresh gops p n) s Q ms.

Theorem gz_comp_okEs :
  gz_comp_stmtEs usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok wr_refused.
Proof.
  unfold gz_comp_stmtEs. intros g file Hmode Hfresh Hmsgok Houtok Hsz Hsh Hain31.
  unfold gz_contract, call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv ([[Hfile Hrelw] Hok] & Ea0 & Ea1 & Hwr & Hst & Hpl) Hlo Hsp Hfc.
  subst a0 a1. unfold gzio_pc_u.
  destruct (gz_rel_e_weak_fix m file g Hrelw) as (bf & Hrel). clear Hrelw.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst0. pose proof Hst0 as (Hlo0 & _ & _).
  pose proof (Hstk_nn FGz_init) as Hsi.
  assert (Hspm : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) <= bv_unsigned sp)
    by (rewrite sp_minus by lia; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst1.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss_all. cbn [owned gz_allocs] in Hss_all.
  pose proof Hss_all as Hssep. cbn [fp_of map] in Hssep.
  apply Forall_inv in Hssep. cbn [fst snd] in Hssep. rewrite <- Hfile in Hssep. unfold GZ_STATE_SIZE in Hssep.
  (* the prologue: the frame, the size test *)
  pose proof Hrel as Hrel0. rewrite Hfile in Hrel0.
  pose proof Hrel as Hrelc.
  destruct Hrelc as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. clear Hzs Hfields Hmem Hz.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  (* the prologue's stores stay in its own 80 bytes (direct mode reads a buffer below gz_comp's whole stack) *)
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU2.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as HAal. rewrite <- Hfile in HAal.
  pose proof (Hcstk CWrite). carve_frame 80%nat Hst1.
  lazymatch goal with FR : rw_cells _ _ _ [CB 80 ?jk] |- _ =>
    apply (rw_cells_split_CB usegs _ _ [] 80 jk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity];
    cbn [mk_CB_cells app] in FR
  end.
  unfold implM. apply impl_from_evt.
  (* S6, MU: the pushes, [mv s0,a0], the handle's alignment check (UBSan), [mv s2,a1], the size load *)
  do 11 zstep. zstep. zstep. zstep. br_trap. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m0 end.
  zstep.
  assert (HenvP : forall O, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m m0 -> wmono usegs m m0 ->
                  mem_inv usegs m0 -> env c s m0 O (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo).
  { intros O HO HMU HWM HMI. eapply (Lpush c s m m0 O sp _ tp lo HO); [rewrite sp_minus by lia; lia| |exact HWM| exact HMI].
    eapply munch_weaken; [| exact HMU]. intros x Hx. destruct Hx as [Hx1 _]. split; [exact Hx1| exact I]. }
  assert (Hrel1 : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout dblocks
                    iblocks m0 (addr (g_self g)) g).
  { apply (gz_rel_keep_s (fl := fun _ : bool => bf) m m0 g); [exact Hrel0| exact Hsh|].
    eapply disj_all_keeps; [exact MU| exact WM|]. unfold gz_fp. refine (Forall_impl _ _ Hss_all).
    intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I]. }
  rewrite sx32_wz by lia. brf Ksz.
  2:{ exfalso. apply Hsz. first [exact Ksz | (apply (mod64_int_eq_l _ 0 Ksz); lia)]. }
  ileave. unfold gz_comp. rewrite (proj2 (Z.eqb_neq _ _) Hsz). rewrite gbind_mbind, gret_mret. apply implM_ret_bind.
  cbv beta iota. change (0 =? -1) with false. cbv beta iota.
  match goal with |- implM _ _ _ ?P _ => set (Q := P) end.
  clear Hhead.
  pose proof (Lloc c s m m0 sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia])) as Hfr0m.
  assert (Henv0 : env c s m0 (owned dblocks iblocks (Some g)) (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo)
    by exact (HenvP _ Henv MU WM Hmi).
  destruct (law_errno_cell _ _ _ _ _ _ _ Henv0) as ([ev ER] & TP1 & TP2 & TPO).
  (* S6, MU: UErrno14 states the cell at GzU.Usegs.usegs (the same segments as UImage's [usegs], another constant) *)
  change Usegs.usegs with usegs in ER.
  assert (Hin_b0 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some g))))
    by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Hfile; reflexivity).
  pose proof (proj1 (Forall_forall _ _) TPO _ Hin_b0) as TP3. cbn [fst snd] in TP3.
  (* the refused write's common tail at 0x186a8 (1.4), both modes: errno in a0; text = strerror(errno);
     gz_error(state, Z_ERRNO, text); -1 through the epilogue. The handle is [g] up to again: again = 0 before the
     write, and again = 1 after it on EAGAIN. *)
  pose (QS := fun (r : G * Z) (st' : St) (ms' : machine_state) => snd r = -1 /\ Q r st' ms').
  assert (ERRS : forall (v : Z) st1 mq e (ra' t0' t1' t2' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8'
                                 t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     (v = 0 \/ v = 1) ->
     env c st1 mq (owned dblocks iblocks (Some (set_again v (set_again 0 g)))) (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo ->
     frame c s st1 m mq sp [] ->
     gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout dblocks iblocks mq
       (addr (g_self g)) (set_again v (set_again 0 g)) ->
     rw_cells usegs mq (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     frm0 fc' -> 0 < e < 4096 ->
     implM usegs (gbind gops (gz_error gops (set_again v (set_again 0 g)) Z_ERRNO (Some (gstrerror gops e)))
                    (fun g' => gret gops (g', -1))) st1 QS
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) s1' (Z_to_bv 64 e) a1' a2'
                a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x258)%Z)) fc' None mq (seg_rom usegs))).
  { intros v st1 mq e ra' t0' t1' t2' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' t3' t4' t5' t6'
           F' fc' Hv Henv1 Hfr01 Hrelq1 FR1 Hfcq Heq.
    set (gq := set_again v (set_again 0 g)).
    pose proof Hgok as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    pose proof Hstk_es as (Hse1 & Hse2 & Hse3 & Hse4).
    assert (Hsp16' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) mod 16 = 0).
    { rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp. }
    assert (Hshq : in_short gq = true) by exact Hsh.
    assert (Hszq : g_size gq <> 0) by exact Hsz.
    assert (Hgokq : gz_ok gq) by (unfold gq; apply gz_ok_again; [apply gz_ok_again; [exact Hgok| unfold in_int; lia]| destruct Hv as [-> | ->]; unfold in_int; lia]).
    assert (Hfileq : file = addr (g_self gq)) by exact Hfile.
    (* strerror(errno) *)
    unfold implM. apply impl_from_evt.
    zstep. ileave.
    lazymatch goal with
    | |- implM ?sg ?G0 ?sq ?Qq ?msq => refine (implM_pure tt (fun _ => G0) sq Qq msq _)
    end.
    rewrite <- (gret_mret _ tt).
    eapply implM_bind.
    { eapply (Hstrerr (owned dblocks iblocks (Some gq)) (fp_of addr (owned dblocks iblocks (Some gq))) e Heq);
        [exact Henv1| | rewrite sp_minus by lia; lia| exact Hsp16'| exact Hfcq].
      cbv beta. first [reflexivity | (rewrite ?sx32_wz by lia; reflexivity) | (f_equal; lia)]. }
    intros [] st6 ms6 Hp6.
    destruct Hp6 as (q0 & q1 & q2 & c0q & c1q & c2q & c3q & c4q & c5q & c6q & c7q & q3 & q4 & q5 & q6 & F6 & fc6 & m6 &
                     Ems6 & Hfc6 & Henv6 & Hfr6 & Hk6 & (Mq & EM & HMc & HMro & HMl & HMs)).
    subst ms6 c0q. cbv beta.
    lazymatch goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity) end.
    pose proof (gz_rel_keep_s (fl := fun _ : bool => bf) mq m6 gq Hrelq1 Hshq Hk6) as Hrel6.
    pose proof Hrel6 as Hrel6'.
    destruct Hrel6' as (nxt6 & inp6 & outp6 & start6 & skip6 & ni6 & no6 & ti6 & to6 & how6 & eof6 & past6 & rst6 & ao6 &
                        pad06 & pad16 & p16 & p26 & Hhead6 & Hzs6 & Hfields6 & Hmem6 & Hz6 & Hdisj6 & Hrng6).
    pose proof Hmem6 as (_ & _ & _ & Hpm & _).
    assert (Hpin : In (fst (g_path gq), zlen (snd (g_path gq)) + 1) (err_rest_g gq)).
    { unfold err_rest_g. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
    pose proof (owned_err_perm_g gq Hszq) as HOperm.
    pose proof (err_rest_g_sep gq Hszq Hdisj6) as HOsep.
    (* mv a2, a0; li a1, -1; li s2, -1; mv a0, s0; gz_error(state, Z_ERRNO, text) *)
    unfold implM. apply impl_from_evt.
    zstep. zstep. zstep. zstep. zstep. ileave.
    rewrite gbind_mbind.
    eapply implM_bind.
    { eapply (Hgzerr gq Z_ERRNO (Some (gstrerror gops e)) Mq (err_rest_g gq) nxt6 inp6 outp6 start6 skip6 how6 eof6 past6
                rst6 pad06 pad16).
      - unfold in_int, Z_ERRNO. lia.
      - exact Her2'.
      - first [lia | (rewrite <- Hfile; lia) | (rewrite <- Hfileq; lia)].
      - first [(unfold GZ_STATE_SIZE; lia) | (rewrite <- Hfile; unfold GZ_STATE_SIZE; lia)
              | (rewrite <- Hfileq; unfold GZ_STATE_SIZE; lia)].
      - exact Hpl'.
      - exact Hpin.
      - exact HOsep.
      - exact Hmsgok.
      - intros p bs Em. eapply msg_addr_pos; [exact Hrng6| exact Em].
      - eapply Lperm; [exact HOperm| exact Henv6].
      - split; [first [exact Hhead6 | (unfold gz_head in Hhead6; exact Hhead6) | (rewrite <- Hfile; exact Hhead6)
                      | (rewrite <- Hfileq; exact Hhead6)]|].
        split; [split; [exact (proj1 Hpm)| exact Hpt']|].
        split; [first [reflexivity | (rewrite <- Hfile; reflexivity) | (rewrite Hfile; reflexivity)
                      | (rewrite <- Hfileq; reflexivity) | (f_equal; lia)]|].
        split; [rewrite gzw_wz; first [reflexivity | (unfold Z_ERRNO; f_equal; lia)]|].
        split; [exact HMc|]. split; [exact HMro|]. split; [exact HMl|].
        split; [first [reflexivity | (f_equal; lia)]|].
        intros _. exact HMs.
      - rewrite sp_minus by lia. lia.
      - exact Hsp16'.
      - exact Hfc6. }
    intros g' st8 ms8 Hp8.
    destruct Hp8 as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F8 & fc8 & m8 & Ems8 &
                     Hfc8 & Henv8 & Hfr8 & Hk8 & (Her8 & Hmok8 & Hhead8 & Hmsg8)).
    subst ms8. cbv beta.
    lazymatch goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity) end.
    rewrite gret_mret. apply implM_ret.
    assert (Hrel8 : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout dblocks
                      iblocks m8 (addr (g_self g)) g').
    { apply (rel_err_s (fl := fun _ : bool => bf) m6 m8 gq g' Z_ERRNO nxt6 inp6 outp6 start6 skip6 ni6 no6 ti6 to6 how6 eof6
               past6 rst6 ao6 pad06 pad16 p16 p26);
        [exact Hszq| exact Hmode| exact Hshq| exact Hzs6| exact Hfields6| exact Hmem6| exact Hz6| exact Hdisj6
        | exact Hrng6| exact Hk8| exact Her8| exact Hhead8| exact Hmsg8]. }
    pose proof (gz_ok_err gq g' Z_ERRNO Hgokq Her8 ltac:(unfold in_int, Z_ERRNO; lia)) as Hgok8.
    pose proof Her8 as (h' & e' & mg' & Eg' & He' & Hh').
    assert (FR8 : rw_cells usegs m8 (bv_unsigned sp + -80)
                    [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs mq m8 _ _ FR1). intros x Hx. cbn in Hx.
      transitivity (m6 x).
      - apply (Labove _ _ _ _ _ _ _ x Hfr8); [rewrite sp_minus by lia; lia| exact I].
      - apply (Labove _ _ _ _ _ _ _ x Hfr6); [rewrite sp_minus by lia; lia| exact I]. }
    assert (Henv8' : env c st8 m8 (owned dblocks iblocks (Some g')) (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo).
    { eapply Lperm; [| exact Henv8]. apply Permutation_sym. rewrite Eg'.
      exact (owned_err_perm_g (set_msg mg' (set_err e' (set_have h' gq))) Hszq). }
    pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr01 (Ltrans _ _ _ _ _ _ _ _ _
                  (Lmono _ _ _ _ _ _ _ [] [] Hfr6 Hspm (fun x H => H))
                  (Lmono _ _ _ _ _ _ _ [] [] Hfr8 Hspm (fun x H => H)))) as Hfr08.
    assert (Herr8 : err_set (g_err g')).
    { rewrite Eg'. change (err_set e'). unfold err_set.
      destruct He' as [-> | ->]; unfold Z_ERRNO, Z_MEM_ERROR, Z_OK, Z_BUF_ERROR; split; lia. }
    subst g'.
    (* the epilogue at 0x186c0: a0 = s2 = -1, the saved registers back, the frame popped *)
    do 13 zstep.
    apply evt_done. unfold QS. cbv beta. split; [reflexivity|].
    unfold Q, gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc8|].
    split.
    { cbn [fst]. eapply (Lpop c st8 m8 _ sp (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo s m _ Henv8' Henv Hspm).
      rewrite sp_minus by lia. pose proof (stk_of_rw_cells usegs _ _ _ FR8) as Hs'. cbn in Hs'.
      change (Z.of_nat 80) with 80 in Hs'.
      replace (bv_unsigned sp + -80 + 80) with (bv_unsigned sp) in Hs' by lia. exact Hs'. }
    split; [exact Hfr08|].
    split; [apply keeps_nil|].
    cbn [fst snd].
    split; [reflexivity|].
    split.
    { split; [| split; [exact Hfresh| split; [exact Hmok8| exact Houtok]]].
      split; [rewrite gzw_wz; reflexivity|].
      split.
      - split; [exact Hfile|]. rewrite Hfile.
        eapply gz_rel_e_zrd_mono; [| exact Hrel8]. intros bq mq' Sq dq Hq. exists bf. exact Hq.
      - intros g0 Eg0. inversion Eg0; subst g0.
        split; [exact Hgok8| split; [exact Hnz| first [exact Hhi | (unfold GZ_STATE_SIZE; lia)]]]. }
    split; [exact Herr8|].
    split; [reflexivity|].
    split; [split; [reflexivity| split; [reflexivity| split; [intros Hs1 Hr1; split; [exact Hs1| exact Hr1]|
                                                            split; intros Hx; exact Hx]]]|].
    split; [reflexivity|]. split; [reflexivity|]. split; reflexivity. }
  (* the refused write's two entries (0x18674 deflate, 0x18690 direct): errno, and again = 1 on EAGAIN. The handle
     before them is [set_again 0 g] at [m1], what the write kept of it. *)
  pose proof Hrel1 as Hrel1c.
  destruct Hrel1c as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1 &
                      pad01 & pad11 & p11 & p21 & Hhead0 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof Hhead0 as Hhead1. unfold gz_head in Hhead1. unfold GZ_OFF_STRM, zs_head in Hzs1.
  rewrite <- Hfile in Hhead1, Hzs1.
  unfold implM. apply impl_from_evt.
  (* S6, MU: [addi s1,s0,136] sits before the direct test *)
  zstep. rewrite sx32_wz by lia. zstep. zstep. brf Kd.
  - (* deflate mode: no reset pending, into the loop *)
    assert (Hd0 : g_direct g = 0) by (first [exact Kd| apply (mod64_int_eq_l _ 0 Kd); lia]).
    destruct (proj1 Hst Hd0) as (Hao0 & Hxlt & Href & Hr0).
    assert (Erst : rst1 = g_reset g).
    { destruct Hfields1 as (_ & _ & _ & _ & Hfrs & _). apply Hfrs. rewrite Hmode. unfold GZ_WRITE, GZ_READ.
      discriminate. }
    subst rst1.
    assert (Hcl : comp_live g) by (split; [exact Hsz| split; [exact Hmode| exact Hd0]]).
    ileave. rewrite (proj2 (Z.eqb_eq _ _) Hd0). cbn [negb]. rewrite gbind_mbind.
    unfold implM. apply impl_from_evt.
    zstep. rewrite ?sx32_wz by lia. zstep. brf Kr.
    2:{ exfalso. apply Kr.
        first [ (rewrite Hr0; reflexivity) | (rewrite Hr0; vm_compute; reflexivity) ]. }
    ileave. rewrite (proj2 (Z.eqb_eq _ _) Hr0). cbn [negb]. rewrite gret_mret. apply implM_ret_bind. cbv beta iota.
    assert (Eao : ao1 = s_aout (g_strm g)).
    { destruct Hfields1 as (_ & _ & _ & _ & _ & _ & _ & Hfcl & _). exact (proj2 (Hfcl Hcl)). }
    subst ao1.
    rewrite gbind_mbind.
    match goal with |- implM _ (mbind _ ?k) _ _ _ => set (KD := k) end.
    apply implM_bind with (Q1 := fun r s' ms' => implM usegs (KD r) s' Q ms'); [| intros r s' ms' Hr; exact Hr].
    unfold implM. apply impl_from_evt.
    zstep. zstep. zstep. rewrite ?sx32_wz by lia. zstep. zstep. zstep. zstep. zstep.
    ileave.
    (* the loop at 0x18598, first round: avail_out = 0, so the write-out of [x.next, next_out) comes first *)
    destruct gfuel as [|nf] eqn:Egf.
    { cbn [gz_dloop]. rewrite gunr_munr.
      exact (implM_unr usegs s (fun r s' ms' => implM usegs (KD r) s' Q ms') _). }
    cbn [gz_dloop]. rewrite gbind_mbind.
    match goal with |- context [mbind (if _ then ?t else _) ?k] => set (WOt := t); set (K2 := k) end.
    assert (Hpo : exists po, b_ptr (g_out g) = Some po /\ outp1 = addr po).
    { destruct Hfields1 as (_ & Hfo & _). exact (Hfo (conj Hsz (or_intror Hd0))). }
    destruct Hpo as (po & Hpo & Eoutp). subst outp1.
    assert (Hol1 : zlen (b_data (g_out g)) = g_size g).
    { rewrite (Houtlen (conj Hsz (or_intror Hd0))). rewrite Hmode. cbn. lia. }
    assert (Hpo_rng : 0 < addr po /\ addr po + g_size g < 2 ^ 63).
    { assert (Hin : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (po, zlen (b_data (g_out g)))); apply in_owned_out; [exact Hsz| exact Hpo]).
      pose proof Hrng1 as Hr. rewrite Forall_forall in Hr. specialize (Hr _ Hin). cbn [fst snd] in Hr. lia. }
    assert (Eo1 : nxt1 = addr po + x_next (g_x g) /\ no1 = addr po + s_nout (g_strm g)).
    { destruct Hfields1 as (_ & _ & Hfx & _ & _ & _ & _ & Hfcl & _). split.
      - apply (Hfx (conj Hsz (or_intror Hd0))). intros Hr. rewrite Hmode in Hr. unfold GZ_WRITE, GZ_READ in Hr.
        discriminate.
      - exact (proj1 (Hfcl Hcl)). }
    destruct Eo1 as (-> & ->).
    unfold implM. apply impl_from_evt.
    zstep. brf Ka.
    2:{ exfalso. apply Ka. first [exact Hao0 | (rewrite Hao0; reflexivity) | (rewrite Hao0; vm_compute; reflexivity)]. }
    ileave. rewrite (proj2 (Z.eqb_eq _ _) Hao0). cbn [orb].
    unfold implM. apply impl_from_evt.
    zstep. zstep. zstep. brf Kxn.
    1:{ exfalso. rewrite ?unsigned_lit_wrap, ?Z.mod_small in Kxn by lia. lia. }
    (* S6, MU: __errno_location's result is checked for NULL and 4-alignment (UBSan) *)
    destruct (law_errno_ptr _ _ _ _ _ _ _ Henv0) as [TPx1 TPx2].
    pose proof (bv_unsigned_in_range 64 tp) as TPx3. unfold bv_modulus in TPx3.
    change (2 ^ Z.of_N 64) with 18446744073709551616 in TPx3.
    repeat zstep. br_trap. repeat zstep. br_trap.
    ileave. unfold WOt. rewrite gbind_mbind.
    match goal with |- context [mbind (mbind _ ?k1) _] => set (K1 := k1) end.
    match goal with |- ITree.impl _ _ _ _ ?ms =>
      change (implM usegs (mbind (mbind (gz_wloop gops (S nf) g) K1) K2) s
                (fun r s' ms' => implM usegs (KD r) s' Q ms') ms) end.
    apply implM_bind with (Q1 := fun r s' ms' => implM usegs (K2 r) s' (fun r s' ms' => implM usegs (KD r) s' Q ms') ms');
      [| intros r s' ms' Hr; exact Hr].
    eapply implM_bind with (Q1 := QS).
    2:{ intros r st1 ms1 HQS. unfold QS in HQS. destruct HQS as (Er1 & HQ).
        destruct r as [g1 r1]. cbn [fst snd] in Er1. subst r1.
        repeat (first [ exact HQ
                      | progress change (-1 =? -1) with true
                      | progress cbv beta iota zeta
                      | (rewrite gret_mret; apply implM_ret; apply evt_done)
                      | progress unfold K1
                      | progress unfold K2
                      | progress unfold KD ]). }
    (* gz_wloop, first chunk: errno = 0, again = 0, the refused write *)
    cbn [gz_wloop]. rewrite (proj2 (Z.ltb_lt _ _) Hxlt). rewrite gbind_mbind.
    unfold implM. apply impl_from_evt.
    pose proof (munch_refl [(bv_unsigned tp + -164, bv_unsigned tp + -160)] m0) as MU1.
    pose proof (wmono_refl usegs m0) as WM1.
    pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi0.
    clear Hhead1 Hzs1 MU MU2.
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into me end.
    destruct (law_errno c s m0 me (owned dblocks iblocks (Some g)) (Z_to_bv 64 (bv_unsigned sp + -80))
                (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv0 ltac:(rewrite sp_minus by lia; lia)) as [Henve Fre].
    { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & Hx2 & _).
      split; [exact Hx2| exact I]. }
    { exact WM1. }
    { exact Hmi0. }
    { exists (Z_to_bv 64 0). exact ER. }
    assert (Hrele : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout dblocks
                      iblocks me file g).
    { rewrite Hfile. apply (gz_rel_keep_s (fl := fun _ : bool => bf) m0 me g Hrel1 Hsh).
      eapply disj_all_keeps; [exact MU1| exact WM1|]. refine (Forall_impl _ _ TPO).
      intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I]. }
    clear Hfields1 Hmem1 Hz1 Hdisj1 Hrng1. try clear Hhead0.
    destruct Hrele as (nxte & inpe & outpe & starte & skipe & nie & noe & tie & toe & howe & eofe & paste & rste & aoe &
                       pad0e & pad1e & p1e & p2e & Hhead0e & Hzse & Hfieldse & Hmeme & Hze & Hdisje & Hrnge).
    assert (L16 : (16 <= length pad0e)%nat) by (eapply head_cells_pad0_len; exact Hhead0e).
    assert (L12 : (12 <= length (pad0_14 g pad0e))%nat) by (eapply gz_head_pad0_len; exact Hhead0e).
    pose proof Hhead0e as Hheade. unfold gz_head in Hheade. unfold GZ_OFF_STRM, zs_head in Hzse.
    clear Hhead0e MU1 WM1.
    pose proof (munch_refl [(file + 76, file + 80)] me) as MU3. pose proof (wmono_refl usegs me) as WM3.
    pose proof (Lmi _ _ _ _ _ _ _ Henve) as Hmie.
    zstep.
    try rewrite (Z.mod_small (addr po + s_nout (g_strm g))) by lia.
    try rewrite (Z.mod_small (addr po + x_next (g_x g))) by lia.
    try replace (addr po + s_nout (g_strm g) - (addr po + x_next (g_x g))) with (s_nout (g_strm g) - x_next (g_x g))
      by lia.
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into ma end.
    assert (Hrela : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout dblocks
                      iblocks ma (addr (g_self g)) (set_again 0 g)).
    { apply (rel_again_s 0 me ma g nxte inpe outpe starte skipe nie noe tie toe howe eofe paste rste aoe pad0e pad1e
               p1e p2e L16 L12); rewrite <- ?Hfile; assumption. }
    destruct (Lown c s me ma _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henve) as [Henva Hfa].
    { eapply munch_weaken; [| exact MU3]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b0 Hx). lia. }
    { exact WM3. }
    { exact Hmie. }
    change (owned dblocks iblocks (Some g)) with (owned dblocks iblocks (Some (set_again 0 g))) in Henva.
    assert (Hfra : frame c s s m ma sp []).
    { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr0m (Ltrans _ _ _ _ _ _ _ _ _
               (Lmono _ _ _ _ _ _ _ [] [] Fre Hspm (fun x H => H))
               (Lmono _ _ _ _ _ _ _ [] [] Hfa Hspm (fun x H => H)))). }
    assert (FRa : rw_cells usegs ma (bv_unsigned sp + -80)
                    [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) by exact FR.
    set (put := (s_nout (g_strm g) - x_next (g_x g)) `min` GZ_MAXPUT).
    assert (Hput : 0 < put <= GZ_MAXPUT /\ x_next (g_x g) + put <= s_nout (g_strm g)).
    { subst put. unfold GZ_MAXPUT. lia. }
    destruct (Houtok Hcl) as (Hxn & Hao0' & Hnao).
    assert (Hlput : zlen (lsub (b_data (g_out (set_again 0 g))) (x_next (g_x g)) put) = put).
    { unfold zlen, lsub in *. rewrite length_firstn, length_skipn. cbn [set_again g_out]. lia. }
    assert (Hfq : file = addr (g_self (set_again 0 g))) by exact Hfile.
    zstep. brf Kp.
    2:{ rewrite signed64_small in Kp by lia. zstep.
        replace (Z_to_bv 64 1073741824) with (Z_to_bv 64 put)
          by (f_equal; subst put; rewrite Z.min_r; [reflexivity| unfold GZ_MAXPUT; lia]).
        zstep. rewrite sx32_wz by lia. zstep. zstep.
        rewrite (Z.mod_small put 4294967296) by (unfold GZ_MAXPUT in Hput; lia).
        zstep. ileave.
        try match goal with |- ITree.impl _ _ (?cc s) _ ?ms => change (implM usegs cc s QS ms) end.
        eapply implM_bind.
        { eapply (Hwrite_r (owned dblocks iblocks (Some (set_again 0 g))) (g_fd (set_again 0 g))
                    (addr po + x_next (g_x g)) (lsub (b_data (g_out (set_again 0 g))) (x_next (g_x g)) put)).
          - unfold in_int. cbn [set_again g_fd]. lia.
          - rewrite Hlput. unfold GZ_MAXPUT in *. lia.
          - exact Henva.
          - split; [exact Hwr|]. split; [rewrite Hlput; exact Href|].
            pose proof Hrela as Hrelaq.
            destruct Hrelaq as (nxta & inpa & outpa & starta & skipa & nia & noa & tia & toa & howa & eofa & pasta & rsta &
                                aoa & pad0a & pad1a & p1a & p2a & _ & _ & Hfieldsa & Hmema & _ & _ & _).
            assert (Eoa : outpa = addr po).
            { destruct Hfieldsa as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_intror Hd0))) as (p & Ep & Eop).
              change (b_ptr (g_out (set_again 0 g))) with (b_ptr (g_out g)) in Ep.
              rewrite Hpo in Ep. inversion Ep; subst p. exact Eop. }
            subst outpa.
            destruct Hmema as (_ & Hou & _).
            pose proof (proj2 (Hou (conj Hsz (or_intror Hd0)))) as Hwo. cbn [set_again g_out] in Hwo.
            pose proof Hwo as (Hw1 & Hw2 & _). unfold gz_bytes in Hw2. rewrite length_map in Hw2.
            assert (Hxo : 0 <= x_next (g_x g) /\ x_next (g_x g) + put <= Z.of_nat (length (b_data (g_out g))))
              by (unfold zlen in *; lia).
            pose proof (wr_at_below usegs _ _ _ Hmie Hwo ltac:(unfold gz_bytes; rewrite length_map; lia)) as Hb.
            unfold gz_bytes in Hb. rewrite length_map in Hb.
            split; [lia|]. split; [rewrite Hlput; lia|].
            split; [rewrite gzw_wz; reflexivity|]. split; [reflexivity|]. rewrite Hlput. reflexivity.
          - rewrite sp_minus by lia. lia.
          - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
            rewrite Z.mod_add by lia. exact Hsp.
          - exact Hfc. }
        intros r st1 ms1 Hpost1.
        destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                            F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
        subst ms1. destruct HR1 as (e & -> & Heq & Ea0e & Henoq & Hwref). subst e0. cbv beta iota.
        replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x190)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x190)%Z)) by (apply bv_eq; vm_compute; reflexivity).
        assert (Hrel_1 : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout
                           dblocks iblocks m1 file (set_again 0 g))
          by (rewrite Hfq; exact (gz_rel_keep_s (fl := fun _ : bool => bf) ma m1 (set_again 0 g) Hrela Hsh Hkp1)).
        assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -80)
                        [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { apply (rw_cells_agree usegs ma m1 _ _ FRa). intros x Hx. cbn in Hx.
          apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
        assert (Hfr1t : frame c s st1 m m1 sp [])
          by exact (Ltrans _ _ _ _ _ _ _ _ _ Hfra (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))).
        pose proof (law_errno_at _ _ _ _ _ _ _ _ Henv1 Henoq) as ERv. change Usegs.usegs with usegs in ERv.
        unfold implM. apply impl_from_evt.
        zstep. zstep. first [if_lit | idtac].
        zstep. rewrite ?sx32_wz by lia. zstep. zstep. brf Kb.
        + (* not EAGAIN *)
          assert (Hne : e <> 11) by (intros E; apply Kb; rewrite E; reflexivity).
          assert (Hbl : blocked e = false) by (unfold blocked, EAGAIN; apply Z.eqb_neq; exact Hne).
          ileave. rewrite Hbl.
          apply (ERRS 0 st1 m1 e); [left; reflexivity| exact Henv1| exact Hfr1t| rewrite <- Hfile; exact Hrel_1| exact FR1
                                  | exact Hfc1| exact Heq].
        + (* EAGAIN: again = 1 *)
          assert (E11 : e = 11)
            by (first [exact Kb| apply (mod64_int_eq_l _ 11 Kb); lia|
                       rewrite ?unsigned_lit_wrap in Kb; apply (mod64_int_eq_l _ 11 Kb); lia]).
          assert (Hbl : blocked e = true) by (unfold blocked, EAGAIN; apply Z.eqb_eq; exact E11).
          pose proof Hrel_1 as Hrel1e.
          destruct Hrel1e as (nxtf & inpf & outpf & startf & skipf & nif & nof & tif & tof & howf & eoff & pastf & rstf &
                              aof & pad0f & pad1f & p1f & p2f & Hhead0f & Hzsf & Hfieldsf & Hmemf & Hzf & Hdisjf & Hrngf).
          assert (L16f : (16 <= length pad0f)%nat) by (eapply head_cells_pad0_len; exact Hhead0f).
          assert (L12f : (12 <= length (pad0_14 (set_again 0 g) pad0f))%nat) by (eapply gz_head_pad0_len; exact Hhead0f).
          pose proof Hhead0f as Hheadf. unfold gz_head in Hheadf. unfold GZ_OFF_STRM, zs_head in Hzsf.
          clear Hhead0f.
          pose proof (munch_refl [(file + 76, file + 80)] m1) as MU4. pose proof (wmono_refl usegs m1) as WM4.
          pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
          zstep. zstep.
          lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1a end.
          zstep. rewrite ?sx32_wz by lia. zstep.
          assert (Hrel1a : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout
                             dblocks iblocks m1a (addr (g_self g)) (set_again 1 (set_again 0 g))).
          { apply (rel_again_s 1 m1 m1a (set_again 0 g) nxtf inpf outpf startf skipf nif nof tif tof howf eoff pastf rstf
                     aof pad0f pad1f p1f p2f L16f L12f); rewrite <- ?Hfq; assumption. }
          destruct (Lown c st1 m1 m1a _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv1) as [Henv1a Hf1a].
          { eapply munch_weaken; [| exact MU4]. intros x [_ Hx]. split; [| exact I].
            pose proof (outside_mem _ _ _ x Hin_b0 Hx). lia. }
          { exact WM4. }
          { exact Hmi1. }
          ileave. rewrite Hbl.
          apply (ERRS 1 st1 m1a e);
            [right; reflexivity| exact Henv1a
            | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1t (Lmono _ _ _ _ _ _ _ [] [] Hf1a Hspm (fun x H => H)))
            | exact Hrel1a| exact FR1| exact Hfc1| exact Heq]. }
    rewrite signed64_small in Kp by lia.
    replace (Z_to_bv 64 (s_nout (g_strm g) - x_next (g_x g))) with (Z_to_bv 64 put)
      by (f_equal; subst put; rewrite Z.min_l; [reflexivity| unfold GZ_MAXPUT; lia]).
    zstep. rewrite sx32_wz by lia. zstep. zstep.
    rewrite (Z.mod_small put 4294967296) by (unfold GZ_MAXPUT in Hput; lia).
    zstep. ileave.
    try match goal with |- ITree.impl _ _ (?cc s) _ ?ms => change (implM usegs cc s QS ms) end.
    eapply implM_bind.
    { eapply (Hwrite_r (owned dblocks iblocks (Some (set_again 0 g))) (g_fd (set_again 0 g))
                (addr po + x_next (g_x g)) (lsub (b_data (g_out (set_again 0 g))) (x_next (g_x g)) put)).
      - unfold in_int. cbn [set_again g_fd]. lia.
      - rewrite Hlput. unfold GZ_MAXPUT in *. lia.
      - exact Henva.
      - split; [exact Hwr|]. split; [rewrite Hlput; exact Href|].
        pose proof Hrela as Hrelaq.
        destruct Hrelaq as (nxta & inpa & outpa & starta & skipa & nia & noa & tia & toa & howa & eofa & pasta & rsta &
                            aoa & pad0a & pad1a & p1a & p2a & _ & _ & Hfieldsa & Hmema & _ & _ & _).
        assert (Eoa : outpa = addr po).
        { destruct Hfieldsa as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_intror Hd0))) as (p & Ep & Eop).
          change (b_ptr (g_out (set_again 0 g))) with (b_ptr (g_out g)) in Ep.
          rewrite Hpo in Ep. inversion Ep; subst p. exact Eop. }
        subst outpa.
        destruct Hmema as (_ & Hou & _).
        pose proof (proj2 (Hou (conj Hsz (or_intror Hd0)))) as Hwo. cbn [set_again g_out] in Hwo.
        pose proof Hwo as (Hw1 & Hw2 & _). unfold gz_bytes in Hw2. rewrite length_map in Hw2.
        assert (Hxo : 0 <= x_next (g_x g) /\ x_next (g_x g) + put <= Z.of_nat (length (b_data (g_out g))))
          by (unfold zlen in *; lia).
        pose proof (wr_at_below usegs _ _ _ Hmie Hwo ltac:(unfold gz_bytes; rewrite length_map; lia)) as Hb.
        unfold gz_bytes in Hb. rewrite length_map in Hb.
        split; [lia|]. split; [rewrite Hlput; lia|].
        split; [rewrite gzw_wz; reflexivity|]. split; [reflexivity|]. rewrite Hlput. reflexivity.
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc. }
    intros r st1 ms1 Hpost1.
    destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                        F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
    subst ms1. destruct HR1 as (e & -> & Heq & Ea0e & Henoq & Hwref). subst e0. cbv beta iota.
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x190)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0x190)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    assert (Hrel_1 : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout
                       dblocks iblocks m1 file (set_again 0 g))
      by (rewrite Hfq; exact (gz_rel_keep_s (fl := fun _ : bool => bf) ma m1 (set_again 0 g) Hrela Hsh Hkp1)).
    assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -80)
                    [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs ma m1 _ _ FRa). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
    assert (Hfr1t : frame c s st1 m m1 sp [])
      by exact (Ltrans _ _ _ _ _ _ _ _ _ Hfra (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))).
    pose proof (law_errno_at _ _ _ _ _ _ _ _ Henv1 Henoq) as ERv. change Usegs.usegs with usegs in ERv.
    unfold implM. apply impl_from_evt.
    zstep. zstep. first [if_lit | idtac].
    zstep. rewrite ?sx32_wz by lia. zstep. zstep. brf Kb.
    + (* not EAGAIN *)
      assert (Hne : e <> 11) by (intros E; apply Kb; rewrite E; reflexivity).
      assert (Hbl : blocked e = false) by (unfold blocked, EAGAIN; apply Z.eqb_neq; exact Hne).
      ileave. rewrite Hbl.
      apply (ERRS 0 st1 m1 e); [left; reflexivity| exact Henv1| exact Hfr1t| rewrite <- Hfile; exact Hrel_1| exact FR1
                              | exact Hfc1| exact Heq].
    + (* EAGAIN: again = 1 *)
      assert (E11 : e = 11)
        by (first [exact Kb| apply (mod64_int_eq_l _ 11 Kb); lia|
                   rewrite ?unsigned_lit_wrap in Kb; apply (mod64_int_eq_l _ 11 Kb); lia]).
      assert (Hbl : blocked e = true) by (unfold blocked, EAGAIN; apply Z.eqb_eq; exact E11).
      pose proof Hrel_1 as Hrel1e.
      destruct Hrel1e as (nxtf & inpf & outpf & startf & skipf & nif & nof & tif & tof & howf & eoff & pastf & rstf &
                          aof & pad0f & pad1f & p1f & p2f & Hhead0f & Hzsf & Hfieldsf & Hmemf & Hzf & Hdisjf & Hrngf).
      assert (L16f : (16 <= length pad0f)%nat) by (eapply head_cells_pad0_len; exact Hhead0f).
      assert (L12f : (12 <= length (pad0_14 (set_again 0 g) pad0f))%nat) by (eapply gz_head_pad0_len; exact Hhead0f).
      pose proof Hhead0f as Hheadf. unfold gz_head in Hheadf. unfold GZ_OFF_STRM, zs_head in Hzsf.
      clear Hhead0f.
      pose proof (munch_refl [(file + 76, file + 80)] m1) as MU4. pose proof (wmono_refl usegs m1) as WM4.
      pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
      zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1a end.
      zstep. rewrite ?sx32_wz by lia. zstep.
      assert (Hrel1a : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout
                         dblocks iblocks m1a (addr (g_self g)) (set_again 1 (set_again 0 g))).
      { apply (rel_again_s 1 m1 m1a (set_again 0 g) nxtf inpf outpf startf skipf nif nof tif tof howf eoff pastf rstf
                 aof pad0f pad1f p1f p2f L16f L12f); rewrite <- ?Hfq; assumption. }
      destruct (Lown c st1 m1 m1a _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv1) as [Henv1a Hf1a].
      { eapply munch_weaken; [| exact MU4]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b0 Hx). lia. }
      { exact WM4. }
      { exact Hmi1. }
      ileave. rewrite Hbl.
      apply (ERRS 1 st1 m1a e);
        [right; reflexivity| exact Henv1a
        | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1t (Lmono _ _ _ _ _ _ _ [] [] Hf1a Hspm (fun x H => H)))
        | exact Hrel1a| exact FR1| exact Hfc1| exact Heq].
  - (* direct mode: the refused write of the bytes at next_in, which the short source's read picks *)
    assert (Hdn : g_direct g <> 0) by (intro E; apply Kd; rewrite E; reflexivity).
    pose proof (proj2 Hst Hdn) as Hrefd.
    assert (Ha : s_ain (g_strm g) <> 0).
    { intro E. pose proof Hsh as Hq. unfold in_short in Hq. rewrite E in Hq.
      destruct (s_src (g_strm g)); cbn in Hq; discriminate Hq. }
    assert (Hb0q : bytes_at usegs m0 (file + 136) (le8 (Z_to_bv 64 ni1))).
    { pose proof (rw_cells_bytes_at usegs _ _ _ Hzs1) as Hb. cbn [cells_bytes cbytes] in Hb.
      apply bytes_at_app in Hb. exact (proj1 Hb). }
    assert (Hbm : bytes_at usegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni1))).
    { eapply bytes_at_agree; [exact Hb0q|]. intros x Hx. rewrite length_le8 in Hx. unfold GZ_OFF_STRM in Hx.
      first [apply MU2 | symmetry; apply MU2]. cbn [outside]. split; [| exact I]. lia. }
    (* F3 (a'): the stale range inside user space, wherever it lies; the read picks any bytes (zeros here: lps
       refuses the write from the fd and the length alone, reading no byte) *)
    pose proof (Hpl Hdn (Z_to_bv 64 ni1) Hbm) as Hwr1.
    remember (repeat 0 (Z.to_nat (Z.min (s_ain (g_strm g)) GZ_MAXPUT))) as bs eqn:Ebsd.
    assert (Hain0 : 0 < s_ain (g_strm g)) by lia.
    assert (Ebs : zlen bs = Z.min (s_ain (g_strm g)) GZ_MAXPUT)
      by (subst bs; unfold zlen; rewrite repeat_length; unfold GZ_MAXPUT; lia).
    assert (Hbyte : Forall (fun c => 0 <= c < 256) bs)
      by (subst bs; apply Forall_forall; intros y Hy; apply repeat_spec in Hy; lia).
    assert (Hbs0 : 0 <= bv_unsigned (Z_to_bv 64 ni1) /\ bv_unsigned (Z_to_bv 64 ni1) + zlen bs <= UTOP).
    { rewrite Ebs. pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 ni1)) as Rn. split; [lia | exact Hwr1]. }
    ileave. rewrite (proj2 (Z.eqb_neq _ _) Hdn). cbn [negb].
    unfold implM. apply impl_from_evt.
    zstep. rewrite sx32_wz by lia. zstep. brf Ka.
    1:{ exfalso. apply Ha. first [exact Ka| apply (mod64_int_eq_l _ 0 Ka); lia]. }
    (* S6, MU: __errno_location's result is checked for NULL and 4-alignment (UBSan); then next_in, the mask *)
    destruct (law_errno_ptr _ _ _ _ _ _ _ Henv0) as [TPx1 TPx2].
    pose proof (bv_unsigned_in_range 64 tp) as TPx3. unfold bv_modulus in TPx3.
    change (2 ^ Z.of_N 64) with 18446744073709551616 in TPx3.
    repeat zstep. br_trap. repeat zstep. br_trap. zstep. zstep. zstep.
    ileave.
    destruct gfuel as [|nf] eqn:Egf.
    { cbn [gz_direct_loop]. rewrite gunr_munr. first [apply implM_unr | exact (implM_unr usegs s Q _)]. }
    cbn [gz_direct_loop]. rewrite (proj2 (Z.eqb_neq _ _) Ha). cbv zeta.
    unfold in_read. rewrite (Hsh : in_short (set_again 0 g) = true). cbv beta iota zeta.
    rewrite gbind_mbind.
    match goal with |- implM _ (mbind _ ?k) _ _ _ => set (KW := k) end.
    apply implM_bind with (Q1 := fun r s' ms' => implM usegs (KW r) s' Q ms'); [| intros r s' ms' Hr; exact Hr].
    apply (Hpick (g_self g) (s_ain (g_strm g)) s _ _ (bs ++ repeat 0 (Z.to_nat (s_ain (g_strm g) - zlen bs)))).
    { unfold zlen in *. rewrite length_app, repeat_length. lia. }
    { apply Forall_app. split; [exact Hbyte|]. apply Forall_forall. intros y Hy. apply repeat_spec in Hy. lia. }
    cbv beta. unfold KW. cbv beta.
    assert (Efb : firstn (Z.to_nat (Z.min (s_ain (g_strm g)) GZ_MAXPUT))
                    (bs ++ repeat 0 (Z.to_nat (s_ain (g_strm g) - zlen bs))) = bs).
    { rewrite <- Ebs. unfold zlen. rewrite Nat2Z.id, firstn_app, firstn_all, Nat.sub_diag. cbn [firstn].
      apply app_nil_r. }
    rewrite Efb. rewrite gbind_mbind.
    (* 0x18508: errno = 0, avail_in, again = 0 *)
    unfold implM. apply impl_from_evt.
    pose proof (munch_refl [(bv_unsigned tp + -164, bv_unsigned tp + -160)] m0) as MU1.
    pose proof (wmono_refl usegs m0) as WM1.
    pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi0.
    clear MU MU2.
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into me end.
    destruct (law_errno c s m0 me (owned dblocks iblocks (Some g)) (Z_to_bv 64 (bv_unsigned sp + -80))
                (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv0 ltac:(rewrite sp_minus by lia; lia)) as [Henve Fre].
    { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & Hx2 & _).
      split; [exact Hx2| exact I]. }
    { exact WM1. }
    { exact Hmi0. }
    { exists (Z_to_bv 64 0). exact ER. }
    assert (Hrele : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout dblocks
                      iblocks me file g).
    { rewrite Hfile. apply (gz_rel_keep_s (fl := fun _ : bool => bf) m0 me g Hrel1 Hsh).
      eapply disj_all_keeps; [exact MU1| exact WM1|]. refine (Forall_impl _ _ TPO).
      intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I]. }
    clear Hfields1 Hmem1 Hz1 Hdisj1 Hrng1. try clear Hhead0. try clear Hhead1 Hzs1.
    destruct Hrele as (nxte & inpe & outpe & starte & skipe & nie & noe & tie & toe & howe & eofe & paste & rste & aoe &
                       pad0e & pad1e & p1e & p2e & Hhead0e & Hzse & Hfieldse & Hmeme & Hze & Hdisje & Hrnge).
    assert (L16 : (16 <= length pad0e)%nat) by (eapply head_cells_pad0_len; exact Hhead0e).
    assert (L12 : (12 <= length (pad0_14 g pad0e))%nat) by (eapply gz_head_pad0_len; exact Hhead0e).
    pose proof Hhead0e as Hheade. unfold gz_head in Hheade. unfold GZ_OFF_STRM, zs_head in Hzse.
    clear Hhead0e MU1 WM1.
    pose proof (munch_refl [(file + 76, file + 80)] me) as MU3. pose proof (wmono_refl usegs me) as WM3.
    pose proof (Lmi _ _ _ _ _ _ _ Henve) as Hmie.
    zstep. zstep. zstep. rewrite ?sx32_wz by lia.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into ma end.
    assert (Hrela : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout dblocks
                      iblocks ma (addr (g_self g)) (set_again 0 g)).
    { apply (rel_again_s 0 me ma g nxte inpe outpe starte skipe nie noe tie toe howe eofe paste rste aoe pad0e pad1e
               p1e p2e L16 L12); rewrite <- ?Hfile; assumption. }
    destruct (Lown c s me ma _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henve) as [Henva Hfa].
    { eapply munch_weaken; [| exact MU3]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b0 Hx). lia. }
    { exact WM3. }
    { exact Hmie. }
    change (owned dblocks iblocks (Some g)) with (owned dblocks iblocks (Some (set_again 0 g))) in Henva.
    assert (Hfra : frame c s s m ma sp []).
    { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr0m (Ltrans _ _ _ _ _ _ _ _ _
               (Lmono _ _ _ _ _ _ _ [] [] Fre Hspm (fun x H => H))
               (Lmono _ _ _ _ _ _ _ [] [] Hfa Hspm (fun x H => H)))). }
    assert (FRa : rw_cells usegs ma (bv_unsigned sp + -80)
                    [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) by exact FR.
    assert (Hfq : file = addr (g_self (set_again 0 g))) by exact Hfile.
    zstep. brf Kp.
    2:{ try (rewrite signed64_small in Kp by lia).
        zstep.
        replace (Z_to_bv 64 1073741824) with (Z_to_bv 64 (Z.min (s_ain (g_strm g)) GZ_MAXPUT))
          by (f_equal; rewrite Z.min_r; [reflexivity| unfold GZ_MAXPUT; lia]).
    zstep. rewrite sx32_wz by first [lia | (unfold GZ_MAXPUT in *; lia)]. zstep.
    ileave.
    try (match goal with |- ITree.impl _ _ (?cc s) _ ?ms => change (implM usegs cc s Q ms) end).
    eapply implM_bind.
    { eapply (Hwrite_r (owned dblocks iblocks (Some (set_again 0 g))) (g_fd (set_again 0 g))
                (bv_unsigned (Z_to_bv 64 ni1)) bs).
      - unfold in_int. cbn [set_again g_fd]. lia.
      - rewrite Ebs. unfold GZ_MAXPUT. lia.
      - exact Henva.
      - split; [exact Hwr|]. split; [rewrite Ebs; exact Hrefd|]. split; [exact (proj1 Hbs0)|].
        split; [exact (proj2 Hbs0)|].
        split; [rewrite gzw_wz; reflexivity|]. split; [rewrite Z_to_bv_bv_unsigned; reflexivity|].
        rewrite Ebs. reflexivity.
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc. }
    intros r st1 ms1 Hpost1.
    destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                        F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
    subst ms1. destruct HR1 as (e & -> & Heq & Ea0e & Henoq & Hwref). subst e0. cbv beta iota.
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0xa8)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0xa8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    assert (Hrel_1 : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout
                       dblocks iblocks m1 file (set_again 0 g))
      by (rewrite Hfq; exact (gz_rel_keep_s (fl := fun _ : bool => bf) ma m1 (set_again 0 g) Hrela Hsh Hkp1)).
    assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -80)
                    [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs ma m1 _ _ FRa). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
    assert (Hfr1t : frame c s st1 m m1 sp [])
      by exact (Ltrans _ _ _ _ _ _ _ _ _ Hfra (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))).
    pose proof (law_errno_at _ _ _ _ _ _ _ _ Henv1 Henoq) as ERv. change Usegs.usegs with usegs in ERv.
    unfold implM. apply impl_from_evt.
    zstep. zstep. first [if_lit | idtac].
    zstep. rewrite ?sx32_wz by lia. zstep. zstep. brf Kb.
    + (* not EAGAIN *)
      assert (Hne : e <> 11) by (intros E; apply Kb; rewrite E; reflexivity).
      assert (Hbl : blocked e = false) by (unfold blocked, EAGAIN; apply Z.eqb_neq; exact Hne).
      ileave. rewrite Hbl.
      eapply implM_mono.
      { apply (ERRS 0 st1 m1 e); [left; reflexivity| exact Henv1| exact Hfr1t| rewrite <- Hfile; exact Hrel_1| exact FR1
                                | exact Hfc1| exact Heq]. }
      intros rq stq msq HQ. unfold QS in HQ. exact (proj2 HQ).
    + (* EAGAIN: again = 1 *)
      assert (E11 : e = 11)
        by (first [exact Kb| apply (mod64_int_eq_l _ 11 Kb); lia|
                   rewrite ?unsigned_lit_wrap in Kb; apply (mod64_int_eq_l _ 11 Kb); lia]).
      assert (Hbl : blocked e = true) by (unfold blocked, EAGAIN; apply Z.eqb_eq; exact E11).
      pose proof Hrel_1 as Hrel1e.
      destruct Hrel1e as (nxtf & inpf & outpf & startf & skipf & nif & nof & tif & tof & howf & eoff & pastf & rstf &
                          aof & pad0f & pad1f & p1f & p2f & Hhead0f & Hzsf & Hfieldsf & Hmemf & Hzf & Hdisjf & Hrngf).
      assert (L16f : (16 <= length pad0f)%nat) by (eapply head_cells_pad0_len; exact Hhead0f).
      assert (L12f : (12 <= length (pad0_14 (set_again 0 g) pad0f))%nat) by (eapply gz_head_pad0_len; exact Hhead0f).
      pose proof Hhead0f as Hheadf. unfold gz_head in Hheadf. unfold GZ_OFF_STRM, zs_head in Hzsf.
      clear Hhead0f.
      pose proof (munch_refl [(file + 76, file + 80)] m1) as MU4. pose proof (wmono_refl usegs m1) as WM4.
      pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
      zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1a end.
      zstep. rewrite ?sx32_wz by lia.
      assert (Hrel1a : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout
                         dblocks iblocks m1a (addr (g_self g)) (set_again 1 (set_again 0 g))).
      { apply (rel_again_s 1 m1 m1a (set_again 0 g) nxtf inpf outpf startf skipf nif nof tif tof howf eoff pastf rstf
                 aof pad0f pad1f p1f p2f L16f L12f); rewrite <- ?Hfq; assumption. }
      destruct (Lown c st1 m1 m1a _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv1) as [Henv1a Hf1a].
      { eapply munch_weaken; [| exact MU4]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b0 Hx). lia. }
      { exact WM4. }
      { exact Hmi1. }
      ileave. rewrite Hbl.
      eapply implM_mono.
      { apply (ERRS 1 st1 m1a e);
          [right; reflexivity| exact Henv1a
          | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1t (Lmono _ _ _ _ _ _ _ [] [] Hf1a Hspm (fun x H => H)))
          | exact Hrel1a| exact FR1| exact Hfc1| exact Heq]. }
      intros rq stq msq HQ. unfold QS in HQ. exact (proj2 HQ). }
    try (rewrite signed64_small in Kp by lia).
    replace (Z_to_bv 64 (s_ain (g_strm g))) with (Z_to_bv 64 (Z.min (s_ain (g_strm g)) GZ_MAXPUT))
      by (f_equal; rewrite Z.min_l; [reflexivity| unfold GZ_MAXPUT; lia]).
    zstep. rewrite sx32_wz by first [lia | (unfold GZ_MAXPUT in *; lia)]. zstep.
    ileave.
    try (match goal with |- ITree.impl _ _ (?cc s) _ ?ms => change (implM usegs cc s Q ms) end).
    eapply implM_bind.
    { eapply (Hwrite_r (owned dblocks iblocks (Some (set_again 0 g))) (g_fd (set_again 0 g))
                (bv_unsigned (Z_to_bv 64 ni1)) bs).
      - unfold in_int. cbn [set_again g_fd]. lia.
      - rewrite Ebs. unfold GZ_MAXPUT. lia.
      - exact Henva.
      - split; [exact Hwr|]. split; [rewrite Ebs; exact Hrefd|]. split; [exact (proj1 Hbs0)|].
        split; [exact (proj2 Hbs0)|].
        split; [rewrite gzw_wz; reflexivity|]. split; [rewrite Z_to_bv_bv_unsigned; reflexivity|].
        rewrite Ebs. reflexivity.
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc. }
    intros r st1 ms1 Hpost1.
    destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                        F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
    subst ms1. destruct HR1 as (e & -> & Heq & Ea0e & Henoq & Hwref). subst e0. cbv beta iota.
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0xa8)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gz_comp + 0xa8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    assert (Hrel_1 : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout
                       dblocks iblocks m1 file (set_again 0 g))
      by (rewrite Hfq; exact (gz_rel_keep_s (fl := fun _ : bool => bf) ma m1 (set_again 0 g) Hrela Hsh Hkp1)).
    assert (FR1 : rw_cells usegs m1 (bv_unsigned sp + -80)
                    [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree usegs ma m1 _ _ FRa). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
    assert (Hfr1t : frame c s st1 m m1 sp [])
      by exact (Ltrans _ _ _ _ _ _ _ _ _ Hfra (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))).
    pose proof (law_errno_at _ _ _ _ _ _ _ _ Henv1 Henoq) as ERv. change Usegs.usegs with usegs in ERv.
    unfold implM. apply impl_from_evt.
    zstep. zstep. first [if_lit | idtac].
    zstep. rewrite ?sx32_wz by lia. zstep. zstep. brf Kb.
    + (* not EAGAIN *)
      assert (Hne : e <> 11) by (intros E; apply Kb; rewrite E; reflexivity).
      assert (Hbl : blocked e = false) by (unfold blocked, EAGAIN; apply Z.eqb_neq; exact Hne).
      ileave. rewrite Hbl.
      eapply implM_mono.
      { apply (ERRS 0 st1 m1 e); [left; reflexivity| exact Henv1| exact Hfr1t| rewrite <- Hfile; exact Hrel_1| exact FR1
                                | exact Hfc1| exact Heq]. }
      intros rq stq msq HQ. unfold QS in HQ. exact (proj2 HQ).
    + (* EAGAIN: again = 1 *)
      assert (E11 : e = 11)
        by (first [exact Kb| apply (mod64_int_eq_l _ 11 Kb); lia|
                   rewrite ?unsigned_lit_wrap in Kb; apply (mod64_int_eq_l _ 11 Kb); lia]).
      assert (Hbl : blocked e = true) by (unfold blocked, EAGAIN; apply Z.eqb_eq; exact E11).
      pose proof Hrel_1 as Hrel1e.
      destruct Hrel1e as (nxtf & inpf & outpf & startf & skipf & nif & nof & tif & tof & howf & eoff & pastf & rstf &
                          aof & pad0f & pad1f & p1f & p2f & Hhead0f & Hzsf & Hfieldsf & Hmemf & Hzf & Hdisjf & Hrngf).
      assert (L16f : (16 <= length pad0f)%nat) by (eapply head_cells_pad0_len; exact Hhead0f).
      assert (L12f : (12 <= length (pad0_14 (set_again 0 g) pad0f))%nat) by (eapply gz_head_pad0_len; exact Hhead0f).
      pose proof Hhead0f as Hheadf. unfold gz_head in Hheadf. unfold GZ_OFF_STRM, zs_head in Hzsf.
      clear Hhead0f.
      pose proof (munch_refl [(file + 76, file + 80)] m1) as MU4. pose proof (wmono_refl usegs m1) as WM4.
      pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
      zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1a end.
      zstep. rewrite ?sx32_wz by lia.
      assert (Hrel1a : gz_rel_e usegs addr (fun r => zrd ((fun _ : bool => bf) r)) zri d_tin d_tout i_tin i_tout
                         dblocks iblocks m1a (addr (g_self g)) (set_again 1 (set_again 0 g))).
      { apply (rel_again_s 1 m1 m1a (set_again 0 g) nxtf inpf outpf startf skipf nif nof tif tof howf eoff pastf rstf
                 aof pad0f pad1f p1f p2f L16f L12f); rewrite <- ?Hfq; assumption. }
      destruct (Lown c st1 m1 m1a _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv1) as [Henv1a Hf1a].
      { eapply munch_weaken; [| exact MU4]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b0 Hx). lia. }
      { exact WM4. }
      { exact Hmi1. }
      ileave. rewrite Hbl.
      eapply implM_mono.
      { apply (ERRS 1 st1 m1a e);
          [right; reflexivity| exact Henv1a
          | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1t (Lmono _ _ _ _ _ _ _ [] [] Hf1a Hspm (fun x H => H)))
          | exact Hrel1a| exact FR1| exact Hfc1| exact Heq]. }
      intros rq stq msq HQ. unfold QS in HQ. exact (proj2 HQ).
Qed.

End Stale.

End Comp.

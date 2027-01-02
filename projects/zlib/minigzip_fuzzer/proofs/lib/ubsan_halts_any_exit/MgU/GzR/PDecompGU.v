(*        2026-11-12 (minigzip at zlib 1.4): NEW text.  gz_decomp's G contract with the caller's buffer as the
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
   destination (user = true, gz_read's direct arm), on GzR/PDecompGS's run core.  The kit (the x.have = 0 store,
   the separation and relation lemmas of the inflate call) and the two walks are        's 1.3.1 text
   (GzR/PDecompG.v md5 c23a472868ec72a09d3c526e6c56d210, Section UserT), carried to 1.4's code (RDecomp14's
   segments: frame 96, one exit through the tail) and to the core's shapes. *)
(** MgU copy at zlib 1.4 (      , 2026-11-12): the plain 1.4 text of union u6 (below) over [usegs], minigzip's
    UBSan image MU, with the MgU copies of its GzR imports and MU's pcs. *)

(** * GzR.PDecompGU — gz_decomp's contract on a GZP of any content, the caller's buffer as the destination (zlib 1.4)

    The destination of [PDecompGS]'s core: the client footprint [(Bo, Bo + had)], next_out = Bo + the bytes produced,
    and the buffer's bytes ([ubuf]) with avail_out = had - the bytes produced.
    - the kit: [have0] (the caller's store of x.have = 0 after the call) and what survives it; the inflate call's
      separation ([pfu_infl_sep]) and the handle after it ([pfu_rel_infl] and its kin);
    - [pfu_tail]: the tail from 0x1f064: x.have = the bytes produced, x.next into the caller's buffer, junk / how
      after Z_STREAM_END, the frame popped, 0 or -1; the handle is in relation once x.have = 0 is stored;
    - [pfu_infl]: one inflate call into the rest of the caller's buffer ([GzReadCallsG.inflate_specN] at
      X = the window);
    - [gz_decomp_ok14_true]: [PDecompGS.decomp_body14 true]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image ITree
  ITreeLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls
  GzContractsRs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContracts GzReadCalls GzRFrame RLook PAvail
  GzReadContractsG GzReadContractsGN GzReadCallsG RAvail RAvailG PAvailG PFetchGM PFetchGR RDecompG PDecompGM PDecompGS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzComp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzCompU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma pfu_wa_id : forall x : word, wa (bv_unsigned x) = x.
Proof.
  intros x. unfold wa. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

(** A readable byte that is not read-only is writable. *)
Lemma pfu_wview : forall (m : mem) a b, mrd usegs m a = Some b -> ro_addr usegs a = false -> wview usegs m a <> None.
Proof.
  intros m a b H Hro. unfold mrd in H. unfold wview. destruct (m a) as [b'|] eqn:E; [discriminate|].
  unfold seg_rom, memory_read in H. unfold ro_addr in Hro. cbn [Z.of_N] in H.
  revert H Hro.
  destruct (find_segment usegs (bv_unsigned a) 1) as [seg|] eqn:Ef; intros H Hro; [| discriminate H].
  destruct (seg_writable seg) eqn:Ew; cbn [negb] in Hro; [| discriminate Hro].
  destruct (seg_readable seg) eqn:Er; [| discriminate H].
  destruct (segment_byte_at (seg_bytes seg) (Z.to_N (bv_unsigned a - Z.of_N (seg_base seg)))) eqn:Eb;
    [intros C; discriminate C|].
  exfalso. revert H. unfold segment_read_bytes. change (N.to_nat 1) with (S O). cbv beta iota fix.
  rewrite Eb. intros C. discriminate C.
Qed.

(** A byte writable at [m] and readable at [m''] is writable at [m'']. *)
Lemma pfu_wr0 : forall (m m'' : mem) a b,
  mem_inv usegs m -> wview usegs m a <> None -> mrd usegs m'' a = Some b -> wview usegs m'' a <> None.
Proof.
  intros m m'' a b MI W R. apply (pfu_wview m'' a b R).
  destruct (m a) as [b'|] eqn:E; [exact (mem_inv_ro usegs m a b' MI E)| exact (wview_not_ro usegs m a W E)].
Qed.

(** gz_read's store of x.have = 0 after the call: memory as [m2] but the four bytes at [A], which hold 0. *)
Definition have0 (m2 m'' : mem) (A : Z) : Prop :=
  (forall a : word, bv_unsigned a < A \/ A + 4 <= bv_unsigned a -> m'' a = m2 a) /\ bytes_at usegs m'' A (le4 (wz 0)).

Lemma pfu_have0_wm : forall (m2 m'' : mem) A, mem_inv usegs m2 -> have0 m2 m'' A -> wmono usegs m2 m''.
Proof.
  intros m2 m'' A MI [Hag (HA0 & HAn & Hb)] x W.
  destruct (Z_lt_dec (bv_unsigned x) A) as [L|L]; [| destruct (Z_lt_dec (bv_unsigned x) (A + 4)) as [L'|L']].
  - unfold wview in *. rewrite (Hag x (or_introl L)). exact W.
  - rewrite length_le4 in HAn. pose proof (Hb (Z.to_nat (bv_unsigned x - A)) ltac:(rewrite length_le4; lia)) as R.
    rewrite Z2Nat.id in R by lia. replace (A + (bv_unsigned x - A)) with (bv_unsigned x) in R by lia.
    rewrite pfu_wa_id in R.
    destruct (nth_error (le4 (wz 0)) (Z.to_nat (bv_unsigned x - A))) as [b|] eqn:En.
    + exact (pfu_wr0 m2 m'' x b MI W R).
    + apply nth_error_None in En. rewrite length_le4 in En. lia.
  - assert (E : m'' x = m2 x) by (apply Hag; right; lia). unfold wview in *. rewrite E. exact W.
Qed.

Lemma pfu_have0_munch : forall (m m2 m'' : mem) A, munch [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m m2 ->
  have0 m2 m'' A -> munch [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m m''.
Proof.
  intros m m2 m'' A MU [Hag _] x Hx. pose proof Hx as Hx'. cbn [outside] in Hx'.
  unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx'. rewrite (Hag x ltac:(lia)). apply MU. exact Hx.
Qed.

(** The x.have cell of a head, and the head with 0 there after [have0]. *)
Lemma pfu_have_cell : forall (m : mem) A v cs, rw_cells usegs m A (C4 v :: cs) -> rw_cells usegs m A [C4 v].
Proof.
  intros m A v cs H. change (C4 v :: cs) with ([C4 v] ++ cs) in H. exact (proj1 (rw_cells_app_rs usegs m A _ _ H)).
Qed.

Lemma pfu_head0 : forall (m2 m'' : mem) A v cs,
  rw_cells usegs m2 A (C4 v :: cs) -> mem_inv usegs m2 -> have0 m2 m'' A -> rw_cells usegs m'' A (C4 (wz 0) :: cs).
Proof.
  intros m2 m'' A v cs [[[_ Hwf] Hb] (HA0 & HAn & Hw)] MI H0. pose proof H0 as [Hag Hb0].
  cbn [cells_bytes cbytes] in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb2]. rewrite length_le4 in Hb2.
  change (Z.of_nat 4) with 4 in Hb2. cbn [cells_size csize] in HAn, Hw.
  split; [split; [split; [exact I| exact Hwf]|] |].
  - cbn [cells_bytes cbytes]. apply bytes_at_app. split; [exact Hb0|]. rewrite length_le4. change (Z.of_nat 4) with 4.
    apply (GzCall.bytes_at_agree usegs m2 m'' _ _ Hb2). intros x Hx. apply Hag. right. lia.
  - cbn [cells_size csize]. split; [exact HA0|]. split; [exact HAn|]. intros i Hi.
    apply (pfu_have0_wm m2 m'' A MI H0). apply Hw. exact Hi.
Qed.

Lemma pfu_lput0 : forall (w outb : list Z), lput w 0 outb = outb ++ skipn (length outb) w.
Proof. intros w outb. unfold lput. change (Z.to_nat 0) with 0%nat. cbn [firstn app Nat.add]. reflexivity. Qed.

Section DecompU.
Context {St ptr DS IS Cl : Type} {X : @DCtx St ptr DS IS Cl}.
Local Notation G := (gzst ptr DS IS).

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rliveG := (rd_liveG usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rafterG := (rd_afterG usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).

(** The handle with x.have = 0 stored. *)
Lemma pfu_have0_T : forall (g : G) hw jk xn hv, set_have 0 (gdT hw jk xn hv g) = gdT hw jk xn 0 g.
Proof.
  intros g hw jk xn hv. unfold gdT.
  destruct g as [self [xh xn' xp] mode fd path size want inb out direct junk how again start eof past level strategy
                 reset skip seek err msg strm]. reflexivity.
Qed.

(** What inflate must leave alone of a read handle at user = true: the head, [in], all of [out], the path, the
    message. *)
Definition ikeepU (g : G) (inp outp : Z) : list (Z * Z) :=
  [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM); (inp, inp + zlen (b_data (g_in g)));
   (outp, outp + zlen (b_data (g_out g)));
   (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))] ++ fp_of addr (msg_allocs g).

(** [PDecompGS.pfd_infl_sep] with the window [nw, nw + n) in the caller's buffer, apart from everything the handle
    owns. *)
Lemma pfu_infl_sep : forall (g : G) is pi po off nw n (sp' : word),
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZInf is ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  0 <= off -> off + s_ain (g_strm g) <= zlen (b_data (g_in g)) -> 0 < n ->
  Forall (fun iv => nw + n <= fst iv \/ snd iv <= nw) (gz_fp addr dblocks iblocks g) ->
  (addr pi + off + s_ain (g_strm g) <= nw \/ nw + n <= addr pi + off)
  /\ disj_all ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB)
               :: (nw, nw + n) :: istate_fp addr iblocks (addr (g_self g) + GZ_OFF_STRM) is) (ikeepU g (addr pi) (addr po))
  /\ owned_in addr (oinf g ++ iblocks is)
       ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (iblocks is))
  /\ disjoint_from ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                    :: fp_of addr (iblocks is)) nw n
  /\ owned_in addr (oinf g ++ iblocks is) [(addr pi + off, addr pi + off + s_ain (g_strm g))]
  /\ kx_off addr (oinf g ++ iblocks is) sp' (ikeepU g (addr pi) (addr po)).
Proof.
  intros g is pi po off nw n sp' Hs Hpi Hpo Ez Hdisj Ho0 Ho1 Hn Hcs.
  assert (Efo : fp_of addr (oinf g ++ iblocks is) = gz_fp addr dblocks iblocks g)
    by (rewrite <- (pfd_own_inf g is Hs Ez); reflexivity).
  rewrite <- Efo in Hcs.
  (* the handle's own pieces, the window aside (lia never sees the window's disjunctions with the handle's) *)
  assert (P : disj_all ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB)
                        :: istate_fp addr iblocks (addr (g_self g) + GZ_OFF_STRM) is) (ikeepU g (addr pi) (addr po))
              /\ owned_in addr (oinf g ++ iblocks is)
                   ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (iblocks is))
              /\ owned_in addr (oinf g ++ iblocks is) [(addr pi + off, addr pi + off + s_ain (g_strm g))]
              /\ owned_in addr (oinf g ++ iblocks is) (ikeepU g (addr pi) (addr po))).
  { clear Hcs.
    pose proof (gz_fp_rd addr dblocks iblocks g pi po Hs Hpi Hpo) as Efp.
    unfold z_allocs in Efp. rewrite Ez in Efp. cbn [app] in Efp.
    rewrite Efp in Hdisj.
    unfold owned_in, disj_all, ikeepU, istate_fp. rewrite Efo, Efp.
    unfold msg_allocs in *. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *.
    pose proof (Nat2Z.is_nonneg (length (b_data (g_in g)))) as Hil.
    pose proof (Nat2Z.is_nonneg (length (b_data (g_out g)))) as Hol.
    pose proof (Nat2Z.is_nonneg (length (snd (g_path g)))) as Hpl.
    unfold zlen in *.
    destruct (g_msg g) as [[q cs]|]; unfold fp_of in *; cbn [map app fst snd ivs_disjoint] in *;
      repeat match goal with
             | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
             | H : _ /\ _ |- _ => destruct H
             end; cbn [fst snd] in *;
      (split; [repeat (apply Forall_cons; [cbn [fst snd disjoint_from]; repeat split; try lia;
                                           apply GzComp.disjoint_from_forall;
                                           match goal with H : Forall _ (map _ (iblocks is)) |- _ =>
                                             eapply Forall_impl; [| exact H]; intros [x y] Hxy; cbn [fst snd] in *; lia
                                           end|]); apply Forall_nil|]);
      (split; [apply Forall_cons; [do 2 eexists; split; [left; reflexivity| cbn [fst snd]; lia]|];
               apply Forall_forall; intros iv Hiv; exists (fst iv), (snd iv); split; [repeat right; destruct iv; exact Hiv| lia]|]);
      (split; [apply Forall_cons; [| apply Forall_nil]; do 2 eexists; split; [right; left; reflexivity| cbn [fst snd]; lia]|]);
      repeat (apply Forall_cons; [first [ do 2 eexists; split; [left; reflexivity| cbn [fst snd]; lia]
                                        | do 2 eexists; split; [right; left; reflexivity| cbn [fst snd]; lia]
                                        | do 2 eexists; split; [right; right; left; reflexivity| cbn [fst snd]; lia]
                                        | do 2 eexists; split; [right; right; right; left; reflexivity| cbn [fst snd]; lia]
                                        | do 2 eexists; split; [right; right; right; right; left; reflexivity
                                                               | cbn [fst snd]; lia] ]|]);
      apply Forall_nil. }
  destruct P as (Skx0 & Sso & Sio2 & KO).
  (* the window apart from anything owned *)
  assert (Wo : forall L, owned_in addr (oinf g ++ iblocks is) L ->
                         Forall (fun iv => fst iv + (snd iv - fst iv) <= nw \/ nw + n <= fst iv) L).
  { intros L HL. unfold owned_in in HL. eapply Forall_impl; [| exact HL]. intros [a b] (lo' & hi' & Hin & H1 & H2).
    rewrite Forall_forall in Hcs. specialize (Hcs _ Hin). cbn [fst snd] in *. lia. }
  split; [|split; [|split; [exact Sso|split; [|split; [exact Sio2|]]]]].
  - pose proof (Forall_inv (Wo _ Sio2)) as W. cbn [fst snd] in W. lia.
  - unfold disj_all in *. apply Forall_forall. intros iv Hiv.
    pose proof (proj1 (Forall_forall _ _) Skx0 iv Hiv) as K1. pose proof (proj1 (Forall_forall _ _) (Wo _ KO) iv Hiv) as K2.
    cbn [disjoint_from] in K1 |- *. destruct K1 as [K1a K1b]. split; [exact K1a|]. split; [exact K2| exact K1b].
  - apply GzComp.disjoint_from_forall. eapply Forall_impl; [| exact (Wo _ Sso)]. intros [a b] H. cbn [fst snd] in *. lia.
  - unfold kx_off. unfold owned_in in KO. eapply Forall_impl; [| exact KO]. intros iv H. left. unfold owned_in.
    apply Forall_cons; [exact H| apply Forall_nil].
Qed.

Lemma pfu_allocs_infl : forall (g : G) is is' used outb nb, s_z (g_strm g) = ZInf is -> iblocks is' = iblocks is ++ nb ->
  gz_allocs dblocks iblocks (gd_g3 true g is' used outb) = gz_allocs dblocks iblocks g ++ nb.
Proof.
  intros g is is' used outb nb Ez Eb. unfold gd_g3, gz_allocs, gz_owned, buf_allocs, z_allocs.
  cbn [in_advance set_z set_aout set_ain set_src set_strm g_self g_size g_in g_out g_path g_msg g_strm b_ptr b_data s_z].
  rewrite Ez, Eb. cbn [app]. f_equal. rewrite <- app_assoc. cbn [app]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma pfu_ok_infl : forall (g : G) is' used outb, gz_ok g -> 0 <= used <= s_ain (g_strm g) ->
  zlen outb <= s_aout (g_strm g) -> gz_ok (gd_g3 true g is' used outb).
Proof.
  intros g is' used outb Hok Hu Hob.
  pose proof (Nat2Z.is_nonneg (length outb)) as Hob0.
  unfold gz_ok in Hok |- *. hsp Hok.
  gsplit; try assumption;
    unfold gd_g3;
    cbn [in_advance set_z set_aout set_ain set_src set_strm g_x g_mode g_size g_out g_strm s_ain s_nout s_aout b_data];
    first [ (unfold zlen in *; lia)
          | (intros N; match goal with K : g_mode g <> GZ_READ -> _ |- _ => specialize (K N) end; unfold zlen in *;
             lia) ].
Qed.

Lemma pfu_er_infl : forall (g : G) is' used outb off, er_rd g -> g_mode g = GZ_READ -> s_ain (g_strm g) <> 0 ->
  s_src (g_strm g) = SrcIn off -> 0 <= used <= s_ain (g_strm g) -> er_rd (gd_g3 true g is' used outb).
Proof.
  intros g is' used outb off H Hm Hain Esrc Hu _.
  destruct (H Hm) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18
                      & E19 & E20).
  assert (Hsz : g_size g <> 0) by (intros E; destruct (E6 E) as [EA _]; contradiction).
  destruct (E7 Hain) as (off' & Esrc' & Ho0 & Ho1). rewrite Esrc in Esrc'. injection Esrc' as <-.
  assert (Hebuf : g_err g <> Z_BUF_ERROR) by (intros E; destruct (E18 E) as (_ & E' & _); contradiction).
  unfold gd_g3.
  cbn [in_advance set_z set_aout set_ain set_src set_strm g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct
       g_how g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm s_ain s_nout s_aout s_src
       s_z b_data].
  rewrite Esrc.
  refine (conj E1 (conj E2 (conj _ (conj E4 (conj E5 (conj _ (conj _ (conj E8 (conj E9 (conj E10 (conj E11
         (conj E12 (conj _ (conj _ (conj E15 (conj E16 (conj E17 (conj _ (conj E19 E20))))))))))))))))))).
  - intros Eh. split; [exact (proj1 (E3 Eh))| exists is'; reflexivity].
  - intros E. contradiction.
  - intros _. exists (off + used). split; [reflexivity| lia].
  - intros E. contradiction.
  - intros _. exists is'. reflexivity.
  - intros E. contradiction.
Qed.

(** After inflate at user = true: next_in / avail_in moved by [used], avail_out down by the output, the stream's
    state [is'] with its blocks grown by [nb]; everything else, all of [out] included, as [ikeepU] kept it. *)
Lemma pfu_rel_infl : forall m m' (g : G) is is' used outb nb pi po off nxt inp outp start skip ni no how eof past rst
                            ao pad0 pad1 p1' p2' no' ao',
  let A := addr (g_self g) in
  g_mode g = GZ_READ -> g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  s_z (g_strm g) = ZInf is -> s_ain (g_strm g) <> 0 -> s_src (g_strm g) = SrcIn off ->
  rw_cells usegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps usegs (ikeepU g inp outp) m m' ->
  0 <= used <= s_ain (g_strm g) ->
  iblocks is' = iblocks is ++ nb -> ivs_disjoint (fp_of addr nb) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr nb) ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (gz_fp addr dblocks iblocks g))
         (fp_of addr nb) ->
  rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head (ni + used) (s_ain (g_strm g) - used) (i_tin is') no' ao' (i_tout is') p1' p2') ->
  zri m' (A + GZ_OFF_STRM) is' ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (gd_g3 true g is' used outb).
Proof.
  intros m m' g is is' used outb nb pi po off nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2' no' ao'
         A Hm Hsz Hpi Hpo Ez Hain Hsrc Hhead Hf Hmem Hdisj Hrng Hk Hused Eb Dnb Rnb Xnb Hzs Hzr.
  pose proof Hf as (Hfi & Hfo & Hfx & Hfr & Hfrst & Hfsk & Hfni & Hfcl).
  destruct (Hfi Hsz) as (pi' & Epi & Einp). rewrite Hpi in Epi. injection Epi as <-.
  assert (Hol : out_live g) by (split; [exact Hsz| left; exact Hm]).
  destruct (Hfo Hol) as (po' & Epo & Eoutp). rewrite Hpo in Epo. injection Epo as <-.
  assert (Efp : gz_fp addr dblocks iblocks (gd_g3 true g is' used outb) = gz_fp addr dblocks iblocks g ++ fp_of addr nb)
    by (unfold gz_fp; rewrite (pfu_allocs_infl g is is' used outb nb Ez Eb); unfold fp_of; apply map_app).
  exists nxt, inp, outp, start, skip, (ni + used), no', (i_tin is'), (i_tout is'), how, eof, past, rst, ao', pad0, pad1,
         p1', p2'.
  split.
  { apply (GzCall.rw_cells_agree usegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    unfold head_cells. rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  split; [exact Hzs|].
  split.
  { split; [exact Hfi|]. split; [exact Hfo|]. split; [exact Hfx|]. split; [exact Hfr|]. split; [exact Hfrst|].
    split; [exact Hfsk|].
    split.
    - unfold gd_g3. cbn [in_advance set_z set_aout set_ain set_src set_strm g_strm s_ain s_src].
      intros Ha. specialize (Hfni Hain). revert Hfni.
      destruct (s_src (g_strm g)) as [off'|bs off']; cbv iota; [intros Hni; lia| intros _; exact I].
    - (* [14] the compressing-write and write-mode conjuncts are vacuous on a read handle *)
      split; [intros (_ & Hw & _)| intros Hw]; exfalso; change (g_mode g = GZ_WRITE) in Hw; rewrite Hm in Hw;
        unfold GZ_READ, GZ_WRITE in Hw; lia. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (GzCall.u8arr_agree usegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. apply (GzCall.u8arr_agree usegs m m' _ _ (Hou Hol)).
      eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { unfold gd_g3. cbn [in_advance set_z set_aout set_ain set_src set_strm g_strm s_ain s_src g_in b_data].
      intros Ha. specialize (Huser Hain). revert Huser.
      destruct (s_src (g_strm g)) as [off'|bs off'] eqn:Esrc; cbv iota.
      - intros [Ho Hob']. split; lia.
      - exfalso. congruence. }
    split.
    { apply (GzCall.u8arr_agree usegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. change (g_msg g = Some (p, bs)) in Em. apply (GzCall.u8arr_agree usegs m m' _ _ (Hmsg p bs Em)).
    eapply keeps_agree_iv;
      [exact Hk| unfold ikeepU, msg_allocs; rewrite Em; right; right; right; right; left; reflexivity
      | cbn [fst snd]; lia|].
    cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate, gd_g3. cbn [in_advance set_z set_aout set_ain set_src set_strm g_strm s_z].
    split; [exact Hzr| split; reflexivity]. }
  rewrite Efp. split.
  - apply GzComp.ivs_disjoint_app. split; [exact Hdisj|]. split; [exact Dnb|].
    apply Forall_forall. intros a Ha. apply Forall_forall. intros b Hb.
    rewrite Forall_forall in Xnb. specialize (Xnb b Hb). rewrite Forall_forall in Xnb. specialize (Xnb a Ha). lia.
  - apply Forall_app. split; assumption.
Qed.

Section RunU.
Variables (g0 : G) (c : Cl) (s0 : St) (m0 : mem) (sp tp gp ra : word) (lo : Z).
Variables (s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 : word).
Variable Bo : Z.
Hypothesis Henv0 : env c s0 m0 (own (Some g0)) sp tp lo.
Hypothesis Hlo : lo <= bv_unsigned sp - stack_of FGz_decomp.
Hypothesis Hsp16 : bv_unsigned sp mod 16 = 0.
Hypothesis Hhad0 : 0 < s_aout (g_strm g0) < 2 ^ 31.
Hypothesis HBo : 0 < Bo /\ Bo + s_aout (g_strm g0) < 2 ^ 63.
(** The caller's buffer lies outside the plain image (inflate N's G3). *)
Hypothesis HBimg : Bo + s_aout (g_strm g0) <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Bo.
Hypothesis Hcl0 : client c s0 sp Bo (s_aout (g_strm g0)).

Local Notation usp := (bv_unsigned sp).
Local Notation A := (addr (g_self g0)).
Local Notation had := (s_aout (g_strm g0)).
Local Notation DR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -96)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 136)) (wz had) (wz (-1))
       (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6).

(** The caller's buffer: the bytes produced so far, then the rest of it as it was. *)
Definition ubuf (acc : list Z) (m : mem) : Prop :=
  0 <= zlen acc <= had /\ exists rest : list Z, zlen rest = had - zlen acc /\ u8arr usegs m Bo (gz_bytes (acc ++ rest)).

(** The destination: next_out is the end of the bytes produced; the buffer holds them; avail_out is the room left. *)
Definition NOu (g : G) (acc : list Z) : Z := Bo + zlen acc.

Definition Du (g : G) (acc : list Z) (m : mem) : Prop := ubuf acc m /\ s_aout (g_strm g) = had - zlen acc.

(** gz_decomp's post at user = true ([PDecompGS.decomp_spec14]'s, its user = false clause left out; the relation
    once the caller has stored x.have = 0). *)
Definition Qu : G * list Z * Z -> St -> machine_state -> Prop :=
  gz_post usegs env frame ra sp gp tp s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 c s0 m0 lo [(Bo, Bo + had)] []
    (fun r => own (Some (fst (fst r))))
    (fun r s' m' a0' =>
       a0' = gzw (snd r) /\ (snd r = 0 \/ snd r = -1) /\ g_mode (fst (fst r)) = GZ_READ
       /\ rw_cells usegs m' A [C4 (wz (x_have (g_x (fst (fst r)))))]
       /\ (forall m'' : mem, have0 m' m'' A -> rafterG A (Some (set_have 0 (fst (fst r)))) s' m'')
       /\ same_posG g0 (fst (fst r))
       /\ bytes_at usegs m' Bo (gz_bytes (snd (fst r))) /\ rd_arrG usegs m' Bo had
       /\ (snd r = 0 -> g_size (fst (fst r)) <> 0)
       /\ x_have (g_x (fst (fst r))) = zlen (snd (fst r)) /\ zlen (snd (fst r)) <= had).

Local Notation finvU := (finv g0 c s0 m0 sp tp ra lo s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r [(Bo, Bo + had)]).
Local Notation dinvU := (dinv g0 c s0 m0 sp tp ra lo s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r [(Bo, Bo + had)] NOu Du).
Local Notation tinvU := (tinv g0 c s0 m0 sp tp ra lo s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r [(Bo, Bo + had)] NOu Du).

(** The caller's buffer lies outside the free stack and outside the state block. *)
Lemma pfu_bs : (Bo + had <= lo \/ usp <= Bo) /\ (Bo + had <= A \/ A + GZ_STATE_SIZE <= Bo).
Proof.
  laws. split; [exact (proj2 (proj2 CLAWS) c s0 m0 _ sp tp lo Bo had Henv0 Hcl0)|].
  pose proof (Lcsep c s0 m0 _ sp tp lo Bo had Henv0 Hcl0) as H.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in H.
  rewrite Forall_forall in H. exact (H _ (in_gzfp_self addr dblocks iblocks g0)).
Qed.

(** The caller's buffer is still the caller's, below gz_decomp's frame. *)
Lemma pfu_cl : forall (g : G) s m, finvU g s m -> client c s (wz (usp + -96)) Bo had.
Proof.
  intros g s m (_ & Hfr & _). pose proof (pfd_spi g0 c s0 m0 sp tp lo Henv0 Hlo) as Hspi.
  apply (CLSP c s sp (wz (usp + -96)) Bo had); [| rewrite Hspi; lia].
  exact (proj1 CLAWS c s0 s m0 m sp _ Bo had Hfr Hcl0).
Qed.

Lemma pfu_ubuf_len : forall acc rest, zlen rest = had - zlen acc -> Z.of_nat (length (gz_bytes (acc ++ rest))) = had.
Proof. intros acc rest H. unfold gz_bytes, zlen in *. rewrite length_map, length_app. lia. Qed.

Lemma pfu_ubuf_agree : forall acc (m m' : mem), (forall x : word, Bo <= bv_unsigned x < Bo + had -> m' x = m x) ->
  ubuf acc m -> ubuf acc m'.
Proof.
  intros acc m m' Hag (Hacc & rest & Hr & Hb). split; [exact Hacc|]. exists rest. split; [exact Hr|].
  apply (GzCall.u8arr_agree usegs m m' _ _ Hb). intros x Hx. apply Hag. rewrite (pfu_ubuf_len acc rest Hr) in Hx.
  exact Hx.
Qed.

(** The buffer across a call that writes none of it. *)
Lemma pfu_ubuf_call : forall acc s s' (m m' : mem) Xc, frame c s s' m m' (wz (usp + -96)) Xc ->
  client c s (wz (usp + -96)) Bo had -> (forall x, Bo <= x < Bo + had -> outside Xc x) -> ubuf acc m -> ubuf acc m'.
Proof.
  intros acc s s' m m' Xc Hfr Hcl HX. apply pfu_ubuf_agree. intros x Hx.
  exact (proj1 (proj2 CLAWS) c s s' m m' _ Xc Bo had x Hfr Hcl Hx (HX _ Hx)).
Qed.

Lemma pfu_NO_same : forall (g g' : G) acc, dst_same g g' -> NOu g' acc = NOu g acc.
Proof. intros g g' acc _. reflexivity. Qed.

Lemma pfu_D_own : forall (g g' : G) acc (m m' : mem), Du g acc m ->
  munch [(lo, usp); (A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m m' -> wmono usegs m m' -> dst_same g g' -> Du g' acc m'.
Proof.
  intros g g' acc m m' [UB Eao] MU _ (_ & _ & E3). pose proof pfu_bs as (HBs & HBA).
  split; [| rewrite E3; exact Eao].
  apply (pfu_ubuf_agree acc m m'); [| exact UB]. intros x Hx. apply MU. cbn [outside].
  unfold GZ_STATE_SIZE in HBA. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| split; [lia| exact I]].
Qed.

Lemma pfu_D_call : forall (g g' : G) acc s s' (m m' : mem), Du g acc m -> finvU g s m ->
  frame c s s' m m' (wz (usp + -96)) [] -> dst_same g g' -> Du g' acc m'.
Proof.
  intros g g' acc s s' m m' [UB Eao] INV Hfr2 (_ & _ & E3).
  split; [| rewrite E3; exact Eao].
  exact (pfu_ubuf_call acc s s' m m' [] Hfr2 (pfu_cl g s m INV) (fun _ _ => I) UB).
Qed.

(** The tail from 0x1f064 at user = true: x.have = the bytes produced, x.next into the caller's buffer, junk = 0 and
    how = LOOK after Z_STREAM_END; the frame popped; 0, or -1 when [r] is neither Z_OK nor Z_STREAM_END.  The handle
    is in relation once x.have = 0 is stored. *)
Lemma pfu_tail : forall (g : G) (r : Z) acc s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  dinvU g acc s m -> (g_how g = GZIP \/ g_how g = LOOK) -> - 2 ^ 31 <= r < 2 ^ 31 ->
  (r = 1 \/ g_how g = LOOK -> g_err g <> Z_BUF_ERROR) -> frm0 fc ->
  evt usegs (Qu (gdtail true had g r, acc, gdres r) s)
    (MS (DR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz r) t3 t4 t5 t6) F (wz PC_GDC_TAIL) fc None m (seg_rom usegs)).
Proof.
  laws. intros g r acc s m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    (INV & DO & Hao & (UB & Eao)) Hhow Hr Hbuf Hfc.
  unfold NOu in DO.
  pose proof INV as (Henv & Hfr & [j FR] & STK & Hgz & Hm & Her & Hrok & Hpos & MI & Hsz).
  pose proof UB as ((Hacc0 & Hacc) & _).
  pose proof (pfd_env0 g0 c s0 m0 sp tp lo Henv0 Hlo) as (Hlo0 & Hsp63 & HAlo & Hlo96).
  pose proof (pfd_spi g0 c s0 m0 sp tp lo Henv0 Hlo) as Hspi. pose proof Hhad0 as Hhad. pose proof HBo as HBo'.
  pose proof pfu_bs as (HBs & HBA).
  destruct (pfd_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0 &
    pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & EA & Hgok & HA0 & HA63).
  pose proof (Her g eq_refl) as Her0.
  assert (HK : in_int (g_how g) /\ 0 <= x_next (g_x g) <= 2 * g_size g).
  { pose proof Hgok as K. unfold gz_ok in K. hsp K. split; [assumption| split; assumption]. }
  destruct HK as (Hinthow & Hxn).
  pose proof (pfd_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs DO) as ZP.
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  eapply evt_mono.
  { eapply gdc_tail with (A := A) (lo := lo) (had := had) (r := r) (j := j);
      first [exact FR | exact STK | exact GH | exact ZP | exact MI | lia]. }
  intros ms' (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m' & -> & GH' & ZP' & MU & WM & MI'
              & STK').
  rewrite gdtail_T.
  change (if true then x_next (g_x g) else s_nout (g_strm g) - (had - s_aout (g_strm g))) with (x_next (g_x g)).
  set (hw := if r =? 1 then LOOK else g_how g) in *. set (jk := if r =? 1 then 0 else g_junk g) in *.
  replace (had - s_aout (g_strm g)) with (zlen acc) in GH' |- * by lia.
  assert (MU2 : munch [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    unfold GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I]. }
  assert (Hhwi : in_int hw) by (unfold hw; destruct (r =? 1); [exact pfd_in_int_LOOK| exact Hinthow]).
  assert (Hhw1 : hw = g_how g \/ hw = LOOK) by (unfold hw; destruct (r =? 1); [right| left]; reflexivity).
  assert (Hhw2 : hw = LOOK -> g_err g <> Z_BUF_ERROR).
  { unfold hw. destruct (Z.eqb_spec r 1) as [E1|N1]; intros E; apply Hbuf; [left; exact E1| right; exact E]. }
  assert (Hjk : jk = g_junk g \/ jk = 0) by (unfold jk; destruct (r =? 1); [right| left]; reflexivity).
  (* env: the head writes are the handle's own, then the frame pops *)
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. rewrite <- EA in Hn.
    unfold GZ_STATE_SIZE in Hn. unfold GZ_OFF_STRM. lia. }
  destruct (Lown c s m m' _ _ tp lo Henv MUo WM MI') as [Henv' Hfr'].
  assert (STKt : stk usegs m' (bv_unsigned (wz (usp + -96))) usp).
  { rewrite Hspi. eapply pa_stk_sub; [exact STK'| lia]. }
  pose proof (Lpop c s m' _ sp (wz (usp + -96)) tp lo s0 m0 _ Henv' Henv0 ltac:(rewrite Hspi; lia) STKt) as Henv4.
  pose proof (Lmono c s s m m' sp (wz (usp + -96)) [] [(Bo, Bo + had)] Hfr' ltac:(rewrite Hspi; lia) (fun x _ => I))
    as Fr2.
  (* the caller's buffer after the head stores *)
  assert (UB' : ubuf acc m').
  { apply (pfu_ubuf_agree acc m m'); [| exact UB]. intros x Hx. apply MU. cbn [outside].
    unfold GZ_STATE_SIZE in HBA. unfold GZ_OFF_STRM. split; [lia| exact I]. }
  destruct UB' as (_ & rest' & Hrest' & Hbuf').
  unfold Qu, gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbv beta; cbn [fst]; exact Henv4|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2)|].
  split; [apply keeps_nil|].
  cbn [fst snd].
  split; [rewrite pa_gzw_wz; reflexivity|].
  split; [unfold gdres; destruct (r =? Z_STREAM_END); [left; reflexivity| destruct (r =? Z_OK); [left| right];
                                                                           reflexivity]|].
  split; [exact Hm|].
  split; [exact (pfu_have_cell m' A _ _ GH')|].
  split.
  { (* the relation once x.have = 0 is stored *)
    intros m'' H0. rewrite pfu_have0_T.
    assert (MU'' : munch [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m m'') by exact (pfu_have0_munch m m' m'' A MU2 H0).
    assert (WM'' : wmono usegs m m'') by exact (wmono_trans usegs m m' m'' WM (pfu_have0_wm m' m'' A MI' H0)).
    pose proof H0 as [Hag _].
    pose proof (pfu_head0 m' m'' A _ _ GH' MI' H0) as GH''.
    assert (ZP'' : rw_cells usegs m'' (A + 136)
                     (zs_head ni (s_ain (g_strm g)) ti (Bo + zlen acc) (s_aout (g_strm g)) to p1 p2)).
    { apply (pa_rw_cells_eq usegs m' m'' _ _ ZP'). intros x Hx. apply Hag. right.
      rewrite zs_head_size in Hx. change (Z.of_nat (Z.to_nat ZSTREAM_PUB)) with 48 in Hx. lia. }
    assert (Hok'' : gz_ok (gdT hw jk (x_next (g_x g)) 0 g)) by (apply pfd_ok_T; [exact Hgok| exact Hhwi| lia| exact Hxn]).
    split; [| split].
    - eapply (pfd_gzh_T g hw jk (x_next (g_x g)) 0 s m m'' A nxt inp outp start skip ni no ti to past rst ao pad0 pad1 p1
                p2 (Bo + zlen acc - zlen acc) (Bo + zlen acc) (s_aout (g_strm g)));
        first [exact EA | exact HA0 | exact HA63 | exact Hfields | exact Hmem | exact Hz | exact Hdisj | exact Hrng
              | exact Hm | exact Hsz | exact Her0 | exact L16 | exact MU'' | exact WM'' | exact GH'' | exact ZP''
              | exact Hok'' | idtac].
      intros N. exfalso. apply N. reflexivity.
    - intros g1 E. injection E as <-.
      apply pfd_er_T; [exact Her0| exact Hm| exact Hhw1| exact Hhw2| exact Hjk| intros N; exfalso; apply N; reflexivity].
    - intros g1 E _. injection E as <-. exact (Hrok g eq_refl Hm). }
  split; [exact (pfd_same_posG_trans _ _ _ Hpos ltac:(split; [reflexivity| split; [reflexivity| split; reflexivity]]))|].
  split.
  { pose proof Hbuf' as Hb. rewrite GzComp.gzbytes_app, GzCompU.u8arr_app in Hb. exact (proj1 (proj1 Hb)). }
  split.
  { exists (gz_bytes (acc ++ rest')). split; [exact (pfu_ubuf_len acc rest' Hrest')| exact Hbuf']. }
  split; [intros _; exact Hsz|].
  split; [reflexivity| exact Hacc].
Qed.

(** One inflate call of a round at user = true: inflate(strm, Z_NO_FLUSH) into the rest of the caller's buffer; the
    round's handle is in relation again, at the loop invariant with the bytes produced. *)
Lemma pfu_infl : forall (g : G) acc is s m (t0 t1 t2 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  tinvU g acc s m -> 0 < s_aout (g_strm g) -> s_ain (g_strm g) <> 0 -> s_z (g_strm g) = ZInf is -> frm0 fc ->
  implM usegs (gi_inflate gops is (in_avail g) (s_aout (g_strm g))) s
    (fun res s' ms' =>
       let '(is', used, outb, rc, zmsg) := res in
       exists (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
         ms' = MS (DR (wz PC_GDC_INFL_RET) u0 u1 u2 (wz rc) u3 u4 u5 u6 u7 u8 u9 s1v u10 u11 u12 u13) F'
                  (wz PC_GDC_INFL_RET) fc' None m' (seg_rom usegs)
         /\ frm0 fc' /\ tinvU (gd_g3 true g is' used outb) (gd_acc true acc outb) s' m'
         /\ - 2 ^ 31 <= rc < 2 ^ 31 /\ gd_mfact (A + GZ_OFF_STRM + ZSTREAM_PUB) zmsg m')
    (MS (DR (wz PC_GDC_INFL_RET) t0 t1 t2 (wz (A + 136)) (wz 0) a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6) F (wz GDC_INFLATE) fc
        None m (seg_rom usegs)).
Proof.
  laws. intros g acc is s m t0 t1 t2 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 F fc
    ((INV & DO & Hao & (UB & Eao)) & Ehow) Hao0 Hain Ez Hfc.
  unfold NOu in DO.
  pose proof INV as (Henv & Hfr & [j FR] & STK & Hgz & Hm & Her & Hrok & Hpos & MI & Hsz).
  pose proof UB as ((Hacc0 & Hacc) & rest & Hrest & Hbuf).
  pose proof (pfu_cl g s m INV) as Hcl.
  pose proof (pfd_env0 g0 c s0 m0 sp tp lo Henv0 Hlo) as (Hlo0 & Hsp63 & HAlo & Hlo96).
  pose proof (pfd_spi g0 c s0 m0 sp tp lo Henv0 Hlo) as Hspi.
  pose proof (pfd_sp96_mod g0 c s0 m0 sp tp lo Henv0 Hlo Hsp16) as Hsp96.
  pose proof (pfd_stk sp lo Hlo) as (_ & Hstki & _).
  pose proof Hhad0 as Hhad. pose proof pfu_bs as (HBs & HBA).
  destruct (pfd_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0 &
    pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & EA & Hgok & HA0 & HA63).
  pose proof (Her g eq_refl) as Her0.
  destruct (Her0 Hm) as (_ & _ & _ & _ & _ & _ & E7 & _ & E9 & E10 & _).
  destruct (E7 Hain) as (off & Esrc & Hoff0 & Hoff1).
  pose proof Hfields as (Hfi & Hfo & _ & _ & _ & _ & Hfni & _).
  destruct (Hfi Hsz) as (pi & Epi & Einp).
  destruct (Hfo (conj Hsz (or_introl Hm))) as (po & Epo & Eoutp).
  subst inp outp.
  pose proof (Hfni Hain) as Eni. rewrite Esrc in Eni. cbv iota in Eni.
  assert (HK : 0 <= g_size g < 2 ^ 31 /\ 0 <= s_ain (g_strm g) /\ zlen (b_data (g_in g)) = g_size g).
  { pose proof Hgok as K. unfold gz_ok in K. hsp K.
    split; [split; assumption|]. split; [assumption|].
    match goal with K1 : g_size g <> 0 -> _ |- _ => pose proof (K1 Hsz) as Hinl end.
    rewrite Hm, Z.eqb_refl in Hinl. rewrite Hinl. lia. }
  destruct HK as (Hsz31 & Hain0 & Hinl).
  unfold gz_zstate in Hz. rewrite Ez in Hz. destruct Hz as (Hzri & Eti & Eto). subst ti to.
  assert (Linb : zlen (in_avail g) = s_ain (g_strm g)).
  { unfold in_avail. rewrite Esrc. unfold lsub, zlen in *. rewrite length_firstn, length_skipn. lia. }
  (* the window: the rest of the caller's buffer, a slice of it, apart from everything the handle owns *)
  assert (Hrest' : zlen rest = s_aout (g_strm g)) by lia.
  pose proof (CLSUB c s (wz (usp + -96)) Bo had (Bo + zlen acc) (s_aout (g_strm g)) Hcl ltac:(lia) ltac:(lia)
                ltac:(lia)) as Hclw.
  pose proof (Lcsep c s m _ _ tp lo _ _ Henv Hclw) as Hcs.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hcs.
  destruct (pfu_infl_sep g is pi po off (Bo + zlen acc) (s_aout (g_strm g)) (wz (usp + -96)) Hsz Epi Epo Ez Hdisj Hoff0
              ltac:(lia) Hao0 Hcs) as (Sio & Skx & Sso & Sws & Sio2 & Skxo).
  rewrite <- EA in Skx, Sso, Sws.
  pose proof (pfd_own_inf g is Hsz Ez) as Eown.
  pose proof (pfd_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs DO) as ZP.
  rewrite <- Linb, <- Hrest' in ZP.
  rewrite GzComp.gzbytes_app, GzCompU.u8arr_app in Hbuf. destruct Hbuf as [Hpre Hwin].
  assert (Lacc : Z.of_nat (length (gz_bytes acc)) = zlen acc) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  rewrite Lacc in Hwin.
  (* the input apart from the stream (G2), its padded length (G5), the window outside the image (G3) *)
  pose proof (pfd_in_sep g is pi po off Hsz Epi Epo Ez Hdisj Hoff0 ltac:(lia)) as Sin.
  rewrite <- EA in Sin.
  assert (Hain4 : s_ain (g_strm g) + 4 < 2 ^ 31).
  { destruct E9 as [E|E]; [contradiction| clear - E E10 Hoff0 Hoff1; lia]. }
  assert (G3w : Bo + zlen acc + s_aout (g_strm g) <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Bo + zlen acc).
  { pose proof HBimg as HI. clear - HI Hacc0 Hacc Eao Hao0. lia. }
  (* inflate(strm, Z_NO_FLUSH) *)
  rewrite <- Hrest'.
  pose proof (INFLN (oinf g) [(Bo + zlen acc, Bo + zlen acc + zlen rest)] (ikeepU g (addr pi) (addr po)) (A + GZ_OFF_STRM) ni
                (Bo + zlen acc) is (in_avail g) rest p1 p2
                ltac:(lia) ltac:(rewrite Linb; lia) ltac:(rewrite Linb, Hrest'; lia)
                ltac:(intros _; rewrite Hrest'; exact G3w)
                ltac:(right; reflexivity) ltac:(rewrite Hrest'; exact Skx) Sso ltac:(rewrite Hrest'; exact Sws)) as IC.
  clear G3w Hain4.
  unfold call_contract in IC.
  eapply implM_mono.
  { eapply IC; [rewrite <- Eown; exact Henv| | rewrite Hspi; lia| exact Hsp96| exact Hfc].
    cbv beta. split; [exact ZP|]. split; [exact Hzri|]. split.
    { pose proof Hmem as (Hin & _). specialize (Hin Hsz). unfold in_avail. rewrite Esrc, Eni.
      apply (GzCompU.bytes_at_lsub m (addr pi) (b_data (g_in g)) off (s_ain (g_strm g)) (proj1 Hin)); lia. }
    split; [exact Hwin|].
    split; [reflexivity|]. split; [rewrite pa_gzw_wz; reflexivity|].
    split; [rewrite Linb, Eni; exact Sio2|]. split; [rewrite Linb, Eni; exact Sin|].
    split; [exact Skxo| right; rewrite Hrest'; split; [exact Hclw| pose proof HBo as HBo'; clear - HBo' Hacc0 Hacc Eao;
                                                                   split; lia]]. }
  clear Sin.
  intros [[[[is' used] outb] rc] zmsg] s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & HR).
  cbv beta iota in HR.
  destruct HR as (Ea0 & Hrc & _ & Hused & Hob & (p1' & p2' & ZP2) & U2 & Hob8 & Hzri2 & (nb & Enb & Dnb & Rnb & Xnb)
                  & Hmsg2).
  rewrite pa_gzw_wz in Ea0. subst k3.
  rewrite ret_pc_even by (unfold PC_GDC_INFL_RET; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  rewrite Linb in Hused, ZP2. rewrite Hrest' in Hob, ZP2.
  unfold in_int in Hrc.
  assert (Hob0 : 0 <= zlen outb) by (unfold zlen; lia).
  exists k0, k1, k2, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, F', fc', m'.
  split; [reflexivity|]. split; [exact Hfc'|].
  split; [| split; [exact Hrc| exact Hmsg2]].
  (* the round's handle *)
  change (gd_acc true acc outb) with (acc ++ outb).
  assert (Eown3 : own (Some (gd_g3 true g is' used outb)) = oinf g ++ iblocks is').
  { change (own (Some (gd_g3 true g is' used outb))) with (gz_allocs dblocks iblocks (gd_g3 true g is' used outb)).
    rewrite (pfu_allocs_infl g is is' used outb nb Ez Enb).
    change (gz_allocs dblocks iblocks g) with (own (Some g)). rewrite Eown, Enb, app_assoc. reflexivity. }
  assert (Hgz3 : gzh s' m' A (Some (gd_g3 true g is' used outb))).
  { split.
    - split; [exact EA|]. rewrite EA in ZP2, Hzri2, Hhead |- *.
      eapply (pfu_rel_infl m m' g is is' used outb nb pi po off);
        first [exact Hm | exact Hsz | exact Epi | exact Epo | exact Ez | exact Hain | exact Esrc | exact Hhead
               | exact Hfields | exact Hmem | exact Hdisj | exact Hrng | exact Hk2 | exact Enb | exact Dnb | exact Rnb
               | exact ZP2 | exact Hzri2 | lia | idtac].
      rewrite <- Eown in Xnb. exact Xnb.
    - intros g1 E. injection E as <-. split; [| split; assumption].
      apply pfu_ok_infl; [exact Hgok| lia| lia]. }
  assert (Eao3 : s_aout (g_strm (gd_g3 true g is' used outb)) = s_aout (g_strm g) - zlen outb) by reflexivity.
  split; [| exact Ehow].
  split; [| split; [| split]].
  - split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
    + rewrite Eown3. exact Henv2.
    + eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite Hspi; lia|]].
      intros x Hx. cbn [outside] in Hx |- *. split; [lia| exact I].
    + exists j. apply (pa_rw_cells_eq usegs m m' _ _ FR). intros x Hx.
      eapply Labove; [exact Hfr2| rewrite Hspi; lia|].
      cbn [cells_size csize Nat.add] in Hx. cbn [outside]. split; [lia| exact I].
    + pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2. rewrite Hspi in S2. exact S2.
    + exact Hgz3.
    + exact Hm.
    + intros g1 E. injection E as <-.
      apply (pfu_er_infl g is' used outb off); [exact Her0| exact Hm| exact Hain| exact Esrc| lia].
    + intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)).
    + exact (pfd_same_posG_trans _ _ _ Hpos ltac:(split; [reflexivity| split; [reflexivity| split; reflexivity]])).
    + exact MI2.
    + exact Hsz.
  - unfold NOu. rewrite Eao3.
    pose proof (pfd_zs_out _ _ _ _ _ _ _ _ _ _ ZP2) as D2.
    replace (Bo + zlen (acc ++ outb)) with (Bo + zlen acc + zlen outb) by (unfold zlen; rewrite length_app; lia).
    exact D2.
  - rewrite Eao3. unfold zlen in *. lia.
  - split.
    + split.
      { unfold zlen in *. rewrite length_app. lia. }
      exists (skipn (length outb) rest). split.
      { unfold zlen in *. rewrite length_app, length_skipn. lia. }
      rewrite <- app_assoc, GzComp.gzbytes_app, GzCompU.u8arr_app. split.
      * apply (GzCall.u8arr_agree usegs m m' _ _ Hpre). intros x Hx. rewrite Lacc in Hx.
        apply (proj1 (proj2 CLAWS) c s s' m m' _ _ Bo had x Hfr2 Hcl); [lia|].
        cbn [outside]. split; [lia| exact I].
      * rewrite Lacc, <- pfu_lput0. exact U2.
    + rewrite Eao3. unfold zlen in *. rewrite length_app. lia.
Qed.

(** gz_decomp from its entry, user = true. *)
Lemma pfu_decomp : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzh s0 m0 A (Some g0) -> g_mode g0 = GZ_READ -> gz_erG (Some g0) -> rd_okG rd_file (Some g0) s0 ->
  rw_cells usegs m0 (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz had)] -> g_how g0 = GZIP ->
  (exists bs : list byte, Z.of_nat (length bs) = had /\ u8arr usegs m0 Bo bs) -> frm0 fc ->
  implM usegs (gz_decomp gops gfuel g0 true) s0 Qu
    (MS (mkR ra sp gp tp t0 t1 t2 s0r s1r (wz A) a1 a2 a3 a4 a5 a6 a7 s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 t3 t4 t5
             t6) F (wz GDC_DECOMP) fc None m0 (seg_rom usegs)).
Proof.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hgz Hm Her Hrok DO Ehow (bs & Lbs & Hbs) Hfc.
  pose proof Hhad0 as Hhad.
  eapply pfd_decomp with (user := true) (Xf := [(Bo, Bo + had)]) (NO := NOu) (D := Du) (Qd := Qu);
    first [exact Henv0 | exact Hlo | exact Hsp16 | exact Hhad0 | exact pfu_NO_same | exact pfu_D_own
          | exact pfu_D_call | exact pfu_tail | exact pfu_infl | exact Hgz | exact Hm | exact Her | exact Hrok
          | exact Ehow | exact Hfc | idtac].
  - unfold NOu. change (zlen (@nil Z)) with 0. rewrite Z.add_0_r. exact DO.
  - split; [| change (zlen (@nil Z)) with 0; lia].
    split; [change (zlen (@nil Z)) with 0; lia|]. exists (map bv_unsigned bs). split.
    { change (zlen (@nil Z)) with 0. unfold zlen. rewrite length_map. lia. }
    cbn [app]. rewrite GzCall.gz_bytes_unsigned. exact Hbs.
Qed.

End RunU.

(** gz_decomp's contract at user = true (gz_read's direct arm), on the plain image, zlib 1.4: its premise puts the
    caller's buffer outside the image (inflate N's G3). *)
Theorem gz_decomp_ok14_true : decomp_body14 true.
Proof.
  unfold decomp_body14, gz_decomp_half14, gz_decomp_spec14.
  intros g file Bo Ehow Haout Himg.
  destruct (Himg eq_refl) as (HBimg' & _ & _). clear Himg.
  unfold gz_contract, call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv (Hlive & DO & _ & Hbuf) Hlo Hsp Hfc.
  destruct (Hbuf eq_refl) as (HB0 & HB63 & Hcl & Hbs).
  destruct Hlive as ((Hgz & Ea0) & Hm & Her & Hrok). subst a0.
  pose proof Hgz as ((Efile & _) & Hok). subst file.
  change (wz (gzio_pc_u FGz_decomp)) with (wz GDC_DECOMP).
  eapply implM_mono.
  { eapply pfu_decomp with (Bo := Bo);
      first [exact Henv | exact Hlo | exact Hsp | exact Haout | exact Hgz | exact Hm | exact Her | exact Hrok | exact Ehow
             | exact Hfc | exact Hcl | exact Hbs | exact DO | exact HBimg' | lia | idtac]. }
  intros r s' ms' Hq. unfold Qu, gz_post in Hq |- *.
  destruct Hq as (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & w14 & F' & fc' & m' & Hms &
                  Hfc' & Henv' & Hfr' & Hk' & (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10)).
  exists w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, F', fc', m'.
  split; [exact Hms|]. split; [exact Hfc'|]. split; [exact Henv'|]. split; [exact Hfr'|]. split; [exact Hk'|].
  split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [intros C; discriminate C|].
  split; [intros _; split; [exact R4| intros m'' Hag Hb0; exact (R5 m'' (conj Hag Hb0))]|]. split; [exact R6|].
  split; [intros _; split; [exact R7| exact R8]|]. split; [exact R9|].
  intros _. exact R10.
Qed.

End DecompU.

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YP08.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YP08.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YP08.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, its layout of the entry stack and of the auxiliary vector for LPS 727298f3 written anew over a record of the stack's end, the exec file name and CONFIG_RSEQ (lshape), so that many of its definitions, statements and proofs are changed or new, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK14 YK1a YK1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP09 YP0l.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope bv_scope.
Open Scope Z_scope.
Lemma nth_error_app_off : forall {A} (l1 l2 : list A) j,
nth_error (l1 ++ l2) (length l1 + j) = nth_error l2 j.
Proof. intros A l1 l2 j. rewrite nth_error_app2 by lia. f_equal. lia. Qed.
Lemma nth_error_flat_map_le8 : forall (l : list word) k i,
(k < length l)%nat -> (i < 8)%nat ->
nth_error (flat_map word_le8 l) (8 * k + i) = nth_error (word_le8 (nth k l (Z_to_bv 64 0))) i.
Proof.
induction l as [|w l IH]; intros k i Hk Hi; [cbn in Hk; lia|].
cbn [flat_map nth]. destruct k as [|k].
- rewrite nth_error_app1 by (rewrite length_n_to_le_8; lia). f_equal; lia.
- replace (8 * S k + i)%nat with (length (word_le8 w) + (8 * k + i))%nat
by (rewrite length_n_to_le_8; lia).
rewrite nth_error_app_off. apply IH; [cbn in Hk; lia| exact Hi].
Qed.
Lemma nth_error_flatten_strings : forall (l : list (list byte)) k j,
(k < length l)%nat -> (j <= length (nth k l []))%nat ->
nth_error (flatten_strings l) (total_arg_bytes_nat (firstn k l) + j)
= nth_error (nth k l [] ++ [Z_to_bv 8 0]) j.
Proof.
induction l as [|s l IH]; intros k j Hk Hj; [cbn in Hk; lia|].
cbn [flatten_strings flat_map nth firstn] in *. fold (flatten_strings l).
destruct k as [|k].
- change (total_arg_bytes_nat []) with 0%nat. rewrite Nat.add_0_l.
cbn [nth] in Hj. apply nth_error_app1. rewrite length_app. cbn [length]. lia.
- cbn [firstn]. rewrite total_arg_bytes_cons.
replace (length s + 1 + total_arg_bytes_nat (firstn k l) + j)%nat
with (length (s ++ [Z_to_bv 8 0]) + (total_arg_bytes_nat (firstn k l) + j))%nat
by (rewrite length_app; cbn [length]; lia).
rewrite nth_error_app_off. apply IH; [cbn in Hk; lia| exact Hj].
Qed.
Lemma word_le8_nth : forall (w : word) i, (i < 8)%nat ->
nth_error (word_le8 w) i = Some (byte_of_word w (Z.of_nat i)).
Proof.
intros w i Hi.
destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; try reflexivity. lia.
Qed.
Lemma word_le8_st_bytes : forall w : word, word_le8 w = st_bytes 8 w.
Proof. intros w. reflexivity. Qed.
Fixpoint auxv_words (l : list (word * word)) : list word :=
match l with [] => [] | (k, v) :: r => k :: v :: auxv_words r end.
Lemma build_auxv_words : forall l, build_auxv l = flat_map word_le8 (auxv_words l).
Proof.
unfold build_auxv. induction l as [|[k v] l IH]; [reflexivity|].
cbn [flat_map auxv_words fst snd]. rewrite IH, app_assoc. reflexivity.
Qed.
Lemma length_auxv_words : forall l, length (auxv_words l) = (2 * length l)%nat.
Proof. induction l as [|[k v] l IH]; [reflexivity|]. cbn [auxv_words length]. rewrite IH. lia. Qed.
(* The head LPS lays Linux's own block (StackLayout.build_stack_bytes): the head (argc, argv, NULL, envp, NULL,
   the auxv of 27 pairs, or 29 with CONFIG_RSEQ, a zero gap of 0 or 8 bytes, the 16 AT_RANDOM bytes), then the
   arch_align_stack pad, then the strings (argv, envp, the exec file name, each NUL-terminated) and 8 zero bytes
   up to the stack VMA's end [ed_top].  The strings are addressed from that end, so the symbolic layout takes
   the end, the exec file name and CONFIG_RSEQ as a [lshape]. *)
Record lshape := mkLS { ls_top : word; ls_fn : list byte; ls_rseq : bool }.
Definition lshape_of (inp : ProcInput) (draw : EntryDraw) : lshape :=
mkLS (ed_top draw) (in_execfn inp) (kb_rseq (in_kernel inp)).
Definition SP_LO : Z := 0x7fff80000000.
Definition SP_HI : Z := 0x800000000000.
Definition AUXV_N (rseq : bool) : Z := if rseq then 464 else 432.
Lemma AUXV_N_eq : forall rseq, AUXV_N rseq = Z.of_nat (auxv_size rseq).
Proof. intros []; reflexivity. Qed.
Definition n_items (av ev : list (list byte)) : Z := Z.of_nat (length av) + Z.of_nat (length ev) + 3.
Lemma head_size_eq : forall rseq av ev,
Z.of_nat (block_head_size rseq av ev) = 8 * n_items av ev + AUXV_N rseq + 8 * (n_items av ev mod 2) + 16.
Proof.
intros rseq av ev. unfold block_head_size, block_items, n_items. rewrite AUXV_N_eq.
rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul, Nat2Z.inj_mod, !Nat2Z.inj_add. reflexivity.
Qed.
Lemma n_items_mod2 : forall av ev, 0 <= n_items av ev mod 2 < 2.
Proof. intros. apply Z.mod_pos_bound. lia. Qed.
Definition z_envp (zsp : Z) (av : list (list byte)) : Z := zsp + 16 + 8 * Z.of_nat (length av).
Definition z_auxv (zsp : Z) (av ev : list (list byte)) : Z :=
z_envp zsp av + 8 * Z.of_nat (length ev) + 8.
Definition z_rand (zsp : Z) (K : lshape) (av ev : list (list byte)) : Z :=
z_auxv zsp av ev + AUXV_N (ls_rseq K) + 8 * (n_items av ev mod 2).
Definition Lstr (K : lshape) (av ev : list (list byte)) : Z :=
Z.of_nat (launch_string_bytes av ev (ls_fn K)).
Lemma Lstr_eq : forall K av ev, Lstr K av ev
= Z.of_nat (total_arg_bytes_nat av) + Z.of_nat (total_arg_bytes_nat ev) + Z.of_nat (length (ls_fn K)) + 1.
Proof. intros. unfold Lstr, launch_string_bytes. rewrite !length_flatten_strings. lia. Qed.
Definition z_strs (K : lshape) (av ev : list (list byte)) : Z := bv_unsigned (ls_top K) - 8 - Lstr K av ev.
Definition z_argv (K : lshape) (av ev : list (list byte)) (k : nat) : Z :=
z_strs K av ev + Z.of_nat (total_arg_bytes_nat (firstn k av)).
Definition z_envs (K : lshape) (av ev : list (list byte)) (k : nat) : Z :=
z_strs K av ev + Z.of_nat (total_arg_bytes_nat av) + Z.of_nat (total_arg_bytes_nat (firstn k ev)).
Definition z_fn (K : lshape) (av ev : list (list byte)) : Z :=
z_strs K av ev + Z.of_nat (total_arg_bytes_nat av) + Z.of_nat (total_arg_bytes_nat ev).
(* What the launch conjunct gives the layout: the head and the strings fit between sp and the stack's end
   (the pad is not clamped), and the end is at most STACK_TOP. *)
Definition lfits (sp : word) (K : lshape) (av ev : list (list byte)) : Prop :=
z_rand (bv_unsigned sp) K av ev + 16 <= z_strs K av ev /\ bv_unsigned (ls_top K) <= SP_HI
/\ bv_unsigned (ls_top K) mod 8 = 0.
Lemma z_rand_head : forall zsp K av ev,
z_rand zsp K av ev = zsp + Z.of_nat (block_head_size (ls_rseq K) av ev) - 16.
Proof. intros. rewrite head_size_eq. unfold z_rand, z_auxv, z_envp, n_items. lia. Qed.
Lemma lfits_launch : forall inp mbase sp brk draw,
entry_launch_ok_va Sv48 (mkEntry sp brk mbase draw) inp ->
lfits sp (lshape_of inp draw) (in_argv inp) (in_envp inp).
Proof.
intros inp mbase sp brk draw Hl.
pose proof (launch_string_base_arith Sv48 inp mbase sp brk draw Hl) as HA.
split.
- rewrite z_rand_head. unfold z_strs, Lstr, lshape_of; cbn [ls_top ls_fn ls_rseq]. lia.
- destruct Hl as ((Hal & Htop & _) & _ & _). unfold lshape_of; cbn [ls_top]. split; [exact Htop|].
unfold page_size in Hal. pose proof (Z.div_mod (bv_unsigned (ed_top draw)) 4096 ltac:(lia)) as Hd.
rewrite Hal, Z.add_0_r in Hd. rewrite Hd. replace (4096 * (bv_unsigned (ed_top draw) / 4096)) with ((512 * (bv_unsigned (ed_top draw) / 4096)) * 8) by lia.
apply Z_mod_mult.
Qed.
Definition NUL : byte := Z_to_bv 8 0.
Definition E0 (sp : word) (K : lshape) (av ev : list (list byte)) (xw : nat -> word) (xd : nat -> list byte) : env :=
let zsp := bv_unsigned sp in
mkEnv (fun n => match n with
| 0 => sp
| 1 => Z_to_bv 64 (z_argv K av ev 0)
| 2 => Z_to_bv 64 (z_argv K av ev 1)
| 3 => Z_to_bv 64 (Z.of_nat (length av))
| 4 => Z_to_bv 64 (z_envp zsp av)
| 5 => Z_to_bv 64 (z_auxv zsp av ev)
| 6 => Z_to_bv 64 (z_rand zsp K av ev)
| _ => xw n
end)%nat
(fun d => match d with
| 0 => nth 0 av [] ++ [NUL]
| 1 => nth 1 av [] ++ [NUL]
| _ => xd d
end)%nat.
Definition UID_DATOM : nat := 4%nat.
Definition uid_bytes (uid : word) : list byte := word_le8 uid.
Definition HWCAP_DATOM : nat := 6%nat.
Definition hwcap_bytes (hw : word) : list byte := word_le8 hw.
Definition RAND_DATOM : nat := 7%nat.
Definition rand_bytes (rnd : EntryDraw) : list byte := at_random_bytes (ed_random rnd).
(* the auxv values the launch fixes and no proof reads: AT_GID/AT_EGID, the ten ARCH_DLINFO words
   (AT_SYSINFO_EHDR, the eight cache words, AT_MINSIGSTKSZ) and AT_EXECFN *)
Definition GID_DATOM : nat := 10%nat.
Definition gid_bytes (gid : word) : list byte := word_le8 gid.
Definition LA_DATOM : nat := 11%nat.
Definition la_words (la : LaunchAuxv) : list word :=
let c := la_cache la in
[la_sysinfo_ehdr la; cw_l1i_size c; cw_l1i_geom c; cw_l1d_size c; cw_l1d_geom c;
cw_l2_size c; cw_l2_geom c; cw_l3_size c; cw_l3_geom c; la_minsigstksz la].
Definition la_bytes (la : LaunchAuxv) (d : nat) : list byte :=
word_le8 (nth (d - LA_DATOM) (la_words la) (Z_to_bv 64 0)).
Definition EXECFN_DATOM : nat := 21%nat.
Definition execfn_bytes (top : word) (fn : list byte) : list byte := word_le8 (at_execfn_ptr top fn).
Lemma length_rand_bytes : forall rnd, length (rand_bytes rnd) = 16%nat.
Proof. intros rnd. reflexivity. Qed.
Lemma length_hwcap_bytes : forall hw, length (hwcap_bytes hw) = 8%nat.
Proof. intros hw. reflexivity. Qed.
Lemma length_uid_bytes : forall uid, length (uid_bytes uid) = 8%nat.
Proof. intros uid. reflexivity. Qed.
Definition lit8 (z : Z) : cval := CVal 8 (SLit z).
Definition auxv_chunks0 (ph : PhdrInfo) (pc : Z) : list chunk :=
[ mkChunk 0 (lit8 33);   mkChunk 8 (CData 11 0 8);
mkChunk 16 (lit8 40);  mkChunk 24 (CData 12 0 8);
mkChunk 32 (lit8 41);  mkChunk 40 (CData 13 0 8);
mkChunk 48 (lit8 42);  mkChunk 56 (CData 14 0 8);
mkChunk 64 (lit8 43);  mkChunk 72 (CData 15 0 8);
mkChunk 80 (lit8 44);  mkChunk 88 (CData 16 0 8);
mkChunk 96 (lit8 45);  mkChunk 104 (CData 17 0 8);
mkChunk 112 (lit8 46); mkChunk 120 (CData 18 0 8);
mkChunk 128 (lit8 47); mkChunk 136 (CData 19 0 8);
mkChunk 144 (lit8 51); mkChunk 152 (CData 20 0 8);
mkChunk 160 (lit8 16); mkChunk 168 (CData HWCAP_DATOM 0 8);
mkChunk 176 (lit8 6);  mkChunk 184 (lit8 4096);
mkChunk 192 (lit8 17); mkChunk 200 (lit8 100);
mkChunk 208 (lit8 3);  mkChunk 216 (lit8 (Z.of_N (ph_addr ph)));
mkChunk 224 (lit8 4);  mkChunk 232 (lit8 (Z.of_N (ph_ent ph)));
mkChunk 240 (lit8 5);  mkChunk 248 (lit8 (Z.of_N (ph_num ph)));
mkChunk 256 (lit8 7);  mkChunk 264 (lit8 0);
mkChunk 272 (lit8 8);  mkChunk 280 (lit8 0);
mkChunk 288 (lit8 9);  mkChunk 296 (lit8 pc);
mkChunk 304 (lit8 11); mkChunk 312 (CData UID_DATOM 0 8);
mkChunk 320 (lit8 12); mkChunk 328 (CData UID_DATOM 0 8);
mkChunk 336 (lit8 13); mkChunk 344 (CData GID_DATOM 0 8);
mkChunk 352 (lit8 14); mkChunk 360 (CData GID_DATOM 0 8);
mkChunk 368 (lit8 23); mkChunk 376 (lit8 0);
mkChunk 384 (lit8 25); mkChunk 392 (CVal 8 (SOff 6 0)) ].
(* the auxv's tail: AT_EXECFN, the CONFIG_RSEQ pair when the kernel has it, AT_NULL.  A region of its own, so that
   once musl's start-up has walked it the state can drop it and no longer depend on CONFIG_RSEQ. *)
Definition auxv_chunksT (rseq : bool) : list chunk :=
[ mkChunk 400 (lit8 31); mkChunk 408 (CData EXECFN_DATOM 0 8) ]
++ (if rseq then [mkChunk 416 (lit8 27); mkChunk 424 (lit8 28); mkChunk 432 (lit8 28); mkChunk 440 (lit8 32);
mkChunk 448 (lit8 0); mkChunk 456 (lit8 0)]
else [mkChunk 416 (lit8 0); mkChunk 424 (lit8 0)]).
Definition R_free (W : Z) : region :=
mkRegion (Some 0%nat) (-W) 0 (-W) 0 [mkChunk (-W) (CZero W)].
Definition R_hdr (two : bool) : region :=
mkRegion (Some 0%nat) 0 (if two then 24 else 16) 0 0
(mkChunk 0 (CVal 8 (SOff 3 0)) :: mkChunk 8 (CVal 8 (SOff 1 0))
:: if two then [mkChunk 16 (CVal 8 (SOff 2 0))] else []).
Definition R_argvnull : region := mkRegion (Some 4%nat) (-8) 0 0 0 [mkChunk (-8) (CVal 8 (SLit 0))].
Definition R_envnull : region := mkRegion (Some 5%nat) (-8) 0 0 0 [mkChunk (-8) (CVal 8 (SLit 0))].
Definition R_auxv (ph : PhdrInfo) (pc : Z) : region :=
mkRegion (Some 5%nat) 0 400 0 0 (auxv_chunks0 ph pc).
Definition R_auxvT (rseq : bool) : region :=
mkRegion (Some 5%nat) 400 (AUXV_N rseq) 0 0 (auxv_chunksT rseq).
Definition R_rand : region := mkRegion (Some 6%nat) 0 16 0 0 [mkChunk 0 (CData RAND_DATOM 0 16)].
Definition R_argv0 : region := mkRegion (Some 1%nat) 0 1 0 0 [mkChunk 0 (CData 0 0 1)].
Definition R_argv1 : region := mkRegion (Some 2%nat) 0 1 0 0 [mkChunk 0 (CData 1 0 1)].
Definition stack_regions (ph : PhdrInfo) (pc : Z) (W : Z) (two rseq : bool) : smem :=
R_free W :: R_hdr two :: R_argvnull :: R_envnull :: R_auxv ph pc :: R_auxvT rseq :: R_rand :: R_argv0
:: (if two then [R_argv1] else []).
Definition K_stack : Z := 4194304.
Definition ptr_fact (al : Z) : afact := mkAF SP_LO (SP_HI - 16) al.
Definition str_fact : afact := mkAF SP_LO (SP_HI - 8) 0.
Definition G0 (two : bool) : facts :=
mkFacts [ (0%nat, mkAF SP_LO SP_HI 4);
(1%nat, str_fact);
(2%nat, str_fact);
(3%nat, mkAF (if two then 2 else 1) 1024 0);
(4%nat, ptr_fact 3);
(5%nat, ptr_fact 3);
(6%nat, ptr_fact 3) ] [] [].
Definition regs0 : list sv := [SLit 0; SLit 0; SOff 0 0].
Definition ss0 (pc : Z) (ph : PhdrInfo) (W : Z) (two rseq : bool) (img : smem) : sstate :=
mkSS pc regs0 (stack_regions ph pc W two rseq ++ img) None (G0 two).
Definition bytes_at (m : word -> option byte) (a : Z) (bs : list byte) : Prop :=
forall j, (j < length bs)%nat -> m (Z_to_bv 64 (a + Z.of_nat j)) = nth_error bs j.
Lemma bytes_at_app_inv : forall m a l1 l2,
bytes_at m a (l1 ++ l2) -> bytes_at m a l1 /\ bytes_at m (a + Z.of_nat (length l1)) l2.
Proof.
intros m a l1 l2 H. split; intros j Hj.
- rewrite <- (nth_error_app1 l1 l2 Hj). apply H. rewrite length_app. lia.
- rewrite <- (nth_error_app_off l1 l2 j).
replace (a + Z.of_nat (length l1) + Z.of_nat j) with (a + Z.of_nat (length l1 + j)) by lia.
apply H. rewrite length_app. lia.
Qed.
Lemma bytes_at_app_l : forall m a l1 l2, bytes_at m a (l1 ++ l2) -> bytes_at m a l1.
Proof. intros m a l1 l2 H. apply (bytes_at_app_inv m a l1 l2 H). Qed.
Lemma bytes_at_app_r : forall m a l1 l2,
bytes_at m a (l1 ++ l2) -> bytes_at m (a + Z.of_nat (length l1)) l2.
Proof. intros m a l1 l2 H. apply (bytes_at_app_inv m a l1 l2 H). Qed.
Lemma bytes_at_le8_nth : forall m a (l : list word) k,
bytes_at m a (flat_map word_le8 l) -> (k < length l)%nat ->
bytes_at m (a + 8 * Z.of_nat k) (word_le8 (nth k l (Z_to_bv 64 0))).
Proof.
intros m a l k H Hk j Hj. rewrite length_n_to_le_8 in Hj.
rewrite <- (nth_error_flat_map_le8 l k j Hk Hj).
replace (a + 8 * Z.of_nat k + Z.of_nat j) with (a + Z.of_nat (8 * k + j)) by lia.
apply H. rewrite length_flat_map_le8. lia.
Qed.
Lemma tab_firstn_S : forall (l : list (list byte)) k, (k < length l)%nat ->
(total_arg_bytes_nat (firstn (S k) l) = total_arg_bytes_nat (firstn k l) + length (nth k l []) + 1)%nat.
Proof.
induction l as [|s l IH]; intros k Hk; [cbn in Hk; lia|].
destruct k as [|k].
- cbn [firstn nth]. rewrite total_arg_bytes_cons, firstn_O. change (total_arg_bytes_nat []) with 0%nat. lia.
- cbn [firstn nth]. rewrite !total_arg_bytes_cons. rewrite IH by (cbn in Hk; lia). lia.
Qed.
Lemma tab_firstn_nth_le : forall (l : list (list byte)) k, (k < length l)%nat ->
(total_arg_bytes_nat (firstn k l) + length (nth k l []) + 1 <= total_arg_bytes_nat l)%nat.
Proof.
intros l k Hk. rewrite <- tab_firstn_S by exact Hk. apply total_arg_bytes_firstn_le.
Qed.
Lemma bytes_at_strings_nth : forall m a (l : list (list byte)) k,
bytes_at m a (flatten_strings l) -> (k < length l)%nat ->
bytes_at m (a + Z.of_nat (total_arg_bytes_nat (firstn k l))) (nth k l [] ++ [Z_to_bv 8 0]).
Proof.
intros m a l k H Hk j Hj. rewrite length_app in Hj. cbn [length] in Hj.
rewrite <- (nth_error_flatten_strings l k j Hk ltac:(lia)).
replace (a + Z.of_nat (total_arg_bytes_nat (firstn k l)) + Z.of_nat j)
with (a + Z.of_nat (total_arg_bytes_nat (firstn k l) + j)) by lia.
apply H. rewrite length_flatten_strings. pose proof (tab_firstn_nth_le l k Hk). lia.
Qed.
Lemma bytes_at_frame : forall m m' a bs,
(forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> m' x = m x) ->
0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
bytes_at m a bs -> bytes_at m' a bs.
Proof.
intros m m' a bs Hfr Ha Hnw H j Hj. rewrite Hfr; [apply H; exact Hj|].
rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?x) with (x mod 2^64). rewrite Z.mod_small by lia. lia.
Qed.
Lemma bytes_at_rdn : forall segs m a bs,
bytes_at m a bs -> rdn segs m (Z_to_bv 64 a) (length bs) = Some bs.
Proof.
intros segs m a bs H. apply (proj2 (rdn_mbytes segs m (length bs) a bs)).
split; [reflexivity|]. intros i Hi. unfold mbyte. rewrite (H i Hi).
destruct (nth_error bs i) eqn:Hn; [reflexivity|].
exfalso. apply nth_error_None in Hn. lia.
Qed.
Lemma bytes_at_mbyte : forall segs m a bs j,
bytes_at m a bs -> (j < length bs)%nat ->
mbyte segs m (a + Z.of_nat j) = nth_error bs j.
Proof.
intros segs m a bs j H Hj. unfold mbyte. rewrite (H j Hj).
destruct (nth_error bs j) eqn:Hn; [reflexivity|].
exfalso. apply nth_error_None in Hn. lia.
Qed.
Lemma regions_wf_app : forall l1 l2, regions_wf (l1 ++ l2) = regions_wf l1 && regions_wf l2.
Proof. induction l1 as [|r l1 IH]; intros l2; cbn; [reflexivity|]. rewrite IH, andb_assoc. reflexivity. Qed.
Lemma pairwise_disjoint_app : forall (En : env) l1 l2,
pairwise_disjoint En l1 -> pairwise_disjoint En l2 ->
(forall r1 r2, In r1 l1 -> In r2 l2 -> extent_disjoint En r1 r2) ->
pairwise_disjoint En (l1 ++ l2).
Proof.
intros En l1; induction l1 as [|r l1 IH]; intros l2 H1 H2 H12; cbn; [exact H2|].
destruct H1 as [Ha H1]. split.
- clear IH H1. induction l1 as [|r' l1 IH']; cbn in *.
+ clear Ha. induction l2 as [|r2 l2 IH2]; cbn; [exact I|]. split.
* apply H12; [left; reflexivity| left; reflexivity].
* apply IH2; [destruct H2; assumption|]. intros r1 r0 Hr1 Hr0. apply H12; [exact Hr1| right; exact Hr0].
+ destruct Ha as [Hrr' Ha]. split; [exact Hrr'|]. apply IH'; [exact Ha|].
intros r1 r2 Hr1 Hr2. apply H12; [destruct Hr1; [left|right;right]; assumption| exact Hr2].
- apply IH; [exact H1| exact H2|]. intros r1 r2 Hr1 Hr2. apply H12; [right; exact Hr1| exact Hr2].
Qed.
Lemma tget_empty : forall (A : Type) (p : positive), tget p (@TEmpty A) = None.
Proof. intros A p. destruct p; reflexivity. Qed.
Lemma mod8_of_mod16 : forall z k, z mod 16 = 0 -> (z + 8 * k) mod 8 = 0.
Proof.
intros z k Hz.
pose proof (Z.div_mod z 16 ltac:(lia)) as Hdm. rewrite Hz, Z.add_0_r in Hdm.
rewrite Hdm. replace (16 * (z / 16) + 8 * k) with ((2 * (z / 16) + k) * 8) by lia. apply Z_mod_mult.
Qed.
Fixpoint zallb (f : Z -> bool) (a : Z) (n : nat) : bool :=
match n with O => true | S n' => f a && zallb f (a + 1) n' end.
Lemma zallb_sound : forall f n a x, zallb f a n = true -> a <= x < a + Z.of_nat n -> f x = true.
Proof.
induction n as [|n IH]; intros a x H Hx; [lia|].
cbn [zallb] in H. apply andb_prop in H as [H1 H2].
destruct (Z.eq_dec x a) as [->|Hne]; [exact H1|].
apply (IH (a + 1)); [exact H2| lia].
Qed.
Definition img_limit : Z := SP_LO - 8388608.
Definition img_byte_ok (segs : list Segment) (a : Z) : bool :=
match img_byte segs a with Some _ => true | None => false end.
Definition img_zero_ok (segs : list Segment) (a : Z) : bool :=
match img_byte segs a with Some b => bv_eqb b (Z_to_bv 8 0) | None => false end.
Definition img_writable_ok (segs : list Segment) (a : Z) : bool :=
match wview segs (fun _ => None) (Z_to_bv 64 a) with Some _ => true | None => false end.
Definition img_chunk_ok (segs : list Segment) (c : chunk) : bool :=
match c_val c with
| CImg len => zallb (img_byte_ok segs) (c_off c) (Z.to_nat len)
| CZero len => zallb (img_zero_ok segs) (c_off c) (Z.to_nat len)
| _ => false
end.
Definition img_region_ok (segs : list Segment) (r : region) : bool :=
match r_base r with
| Some _ => false
| None => (0 <=? r_lo r) && (r_hi r <=? img_limit) && region_wf r
&& zallb (img_writable_ok segs) (r_wlo r) (Z.to_nat (r_whi r - r_wlo r))
&& forallb (img_chunk_ok segs) (r_chunks r)
end.
Definition img_disjoint (r r' : region) : bool := (r_hi r <=? r_lo r') || (r_hi r' <=? r_lo r).
Fixpoint img_pairwise (rs : smem) : bool :=
match rs with [] => true | r :: rs' => forallb (img_disjoint r) rs' && img_pairwise rs' end.
Definition img_check (segs : list Segment) (img : smem) : bool :=
forallb (img_region_ok segs) img && img_pairwise img.
Section h.
Variable segs : list Segment.
Lemma img_regions_base : forall img r,
forallb (img_region_ok segs) img = true -> In r img -> r_base r = None.
Proof.
intros img r H Hin. pose proof (proj1 (forallb_forall _ _) H r Hin) as Hr.
unfold img_region_ok in Hr. destruct (r_base r); [discriminate| reflexivity].
Qed.
Lemma img_regions_hi : forall img r,
forallb (img_region_ok segs) img = true -> In r img -> 0 <= r_lo r /\ r_hi r <= img_limit.
Proof using .
intros img r H Hin. pose proof (proj1 (forallb_forall _ _) H r Hin) as Hr.
unfold img_region_ok in Hr. destruct (r_base r); [discriminate|].
rewrite !andb_true_iff in Hr. destruct Hr as [[[[H1 H2] _] _] _].
apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.
Lemma img_regions_wf : forall img, forallb (img_region_ok segs) img = true -> regions_wf img = true.
Proof using .
induction img as [|r img IH]; cbn; intros H; [reflexivity|].
apply andb_prop in H as [Hr H]. rewrite IH, andb_true_r by exact H.
unfold img_region_ok in Hr. destruct (r_base r); [discriminate|].
rewrite !andb_true_iff in Hr. tauto.
Qed.
Lemma img_pairwise_sound : forall (E : env) img,
forallb (img_region_ok segs) img = true -> img_pairwise img = true -> pairwise_disjoint E img.
Proof.
intros E. induction img as [|r img IH]; cbn; intros Hok H; [exact I|].
apply andb_prop in Hok as [Hr Hok]. apply andb_prop in H as [Hd H].
split; [|apply IH; assumption].
assert (Hb : r_base r = None) by (unfold img_region_ok in Hr; destruct (r_base r); [discriminate|reflexivity]).
clear IH H Hr. induction img as [|r' img IH']; cbn; [exact I|].
cbn in Hd. apply andb_prop in Hd as [Hrr' Hd]. cbn in Hok. apply andb_prop in Hok as [Hr' Hok].
split; [|apply IH'; assumption].
assert (Hb' : r_base r' = None) by (unfold img_region_ok in Hr'; destruct (r_base r'); [discriminate|reflexivity]).
unfold extent_disjoint. rewrite Hb, Hb'. cbn [base_val].
unfold img_disjoint in Hrr'. apply orb_prop in Hrr' as [Hx|Hx]; apply Z.leb_le in Hx; lia.
Qed.
End h.
(* the auxv's tail as words: AT_EXECFN, the CONFIG_RSEQ pair when the kernel has it, AT_NULL *)
Definition auxv_tail_words (K : lshape) : list word :=
[Z_to_bv 64 31; at_execfn_ptr (ls_top K) (ls_fn K)]
++ (if ls_rseq K then [Z_to_bv 64 27; Z_to_bv 64 28; Z_to_bv 64 28; Z_to_bv 64 32] else [])
++ [Z_to_bv 64 0; Z_to_bv 64 0].
Definition auxv_tail_bytes (K : lshape) : list byte := flat_map word_le8 (auxv_tail_words K).
Definition stack_tail (K : lshape) (av ev : list (list byte)) : list byte :=
flatten_strings av ++ flatten_strings ev ++ ls_fn K ++ [NUL] ++ repeat NUL 8.
Section t.
Variable sp : word.
Variable av ev : list (list byte).
Variable K : lshape.
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv av.
Hypothesis Hve : valid_envp ev.
Hypothesis HK : lfits sp K av ev.
Local Abbreviation zsp := (bv_unsigned sp).
Local Abbreviation ztop := (bv_unsigned (ls_top K)).
Lemma zsp_lo : SP_LO <= zsp. Proof using Hsp. exact (proj1 Hsp). Qed.
Lemma zsp_hi : zsp <= SP_HI. Proof using Hsp. exact (proj1 (proj2 Hsp)). Qed.
Lemma zsp_al : zsp mod 16 = 0. Proof using Hsp. exact (proj2 (proj2 Hsp)). Qed.
Lemma zsp_pos : 0 <= zsp. Proof using Hsp. pose proof zsp_lo. unfold SP_LO in *. lia. Qed.
Lemma argc_bounds : 1 <= Z.of_nat (length av) <= 1024. Proof using Hva. exact (proj1 Hva). Qed.
Lemma envc_bound : Z.of_nat (length ev) <= 256. Proof using Hve. exact (proj1 Hve). Qed.
Lemma tab_av_bound : Z.of_nat (total_arg_bytes_nat av) <= 2097152.
Proof using Hva. rewrite <- total_arg_bytes_Z. exact (proj1 (proj2 Hva)). Qed.
Lemma tab_ev_bound : Z.of_nat (total_arg_bytes_nat ev) <= 131072.
Proof using Hve. rewrite <- total_arg_bytes_Z. exact (proj1 (proj2 Hve)). Qed.
Lemma top_hi : ztop <= SP_HI. Proof using HK. exact (proj1 (proj2 HK)). Qed.
Lemma top_al : ztop mod 8 = 0. Proof using HK. exact (proj2 (proj2 HK)). Qed.
Lemma z_rand_strs : z_rand zsp K av ev + 16 <= z_strs K av ev. Proof using HK. exact (proj1 HK). Qed.
Lemma z_fn_end : z_fn K av ev + Z.of_nat (length (ls_fn K)) + 1 + 8 = ztop.
Proof using . unfold z_fn, z_strs. rewrite Lstr_eq. lia. Qed.
Lemma z_rand_ge : z_auxv zsp av ev + AUXV_N (ls_rseq K) <= z_rand zsp K av ev.
Proof using . unfold z_rand. pose proof (n_items_mod2 av ev). lia. Qed.
Lemma AUXV_N_range : 432 <= AUXV_N (ls_rseq K) <= 464.
Proof using . unfold AUXV_N. destruct (ls_rseq K); lia. Qed.
Lemma z_strs_le_fn : z_strs K av ev + Z.of_nat (total_arg_bytes_nat av) <= z_fn K av ev.
Proof using . unfold z_fn. lia. Qed.
Lemma z_argv_end : forall k, (k < length av)%nat ->
z_argv K av ev k + Z.of_nat (length (nth k av [])) + 1
<= z_strs K av ev + Z.of_nat (total_arg_bytes_nat av).
Proof using . intros k Hk. unfold z_argv. pose proof (tab_firstn_nth_le av k Hk). lia. Qed.
Lemma z_envs_end : forall k, (k < length ev)%nat ->
z_envs K av ev k + Z.of_nat (length (nth k ev [])) + 1 <= z_fn K av ev.
Proof using .
intros k Hk. unfold z_envs, z_fn. pose proof (tab_firstn_nth_le ev k Hk). lia.
Qed.
Lemma z_rand_end : z_rand zsp K av ev + 16 < 2^63.
Proof using HK. pose proof z_rand_strs. pose proof z_fn_end. pose proof top_hi.
pose proof (z_strs_le_fn). unfold SP_HI in *. lia. Qed.
Lemma block_fits : z_rand zsp K av ev + 16 <= SP_HI.
Proof using HK. pose proof z_rand_strs. pose proof z_fn_end. pose proof top_hi. pose proof z_strs_le_fn. lia. Qed.
Lemma z_strs_top : z_strs K av ev + Z.of_nat (total_arg_bytes_nat av) + Z.of_nat (total_arg_bytes_nat ev) + 9
<= ztop.
Proof using . pose proof z_fn_end. unfold z_fn in *. lia. Qed.
Lemma z_argv_fits : forall k, (k < length av)%nat ->
z_argv K av ev k + Z.of_nat (length (nth k av [])) + 1 <= SP_HI - 9.
Proof using HK. intros k Hk. pose proof (z_argv_end k Hk). pose proof z_strs_top. pose proof top_hi.
pose proof (Nat2Z.is_nonneg (total_arg_bytes_nat ev)). lia. Qed.
Lemma z_envs_fits : forall k, (k < length ev)%nat ->
z_envs K av ev k + Z.of_nat (length (nth k ev [])) + 1 <= SP_HI - 9.
Proof using HK. intros k Hk. pose proof (z_envs_end k Hk). pose proof z_fn_end. pose proof top_hi. lia. Qed.
Lemma layout_facts :
z_envp zsp av = zsp + 16 + 8 * Z.of_nat (length av)
/\ z_auxv zsp av ev = z_envp zsp av + 8 * Z.of_nat (length ev) + 8
/\ z_auxv zsp av ev + AUXV_N (ls_rseq K) <= z_rand zsp K av ev
/\ z_rand zsp K av ev <= z_auxv zsp av ev + AUXV_N (ls_rseq K) + 8
/\ 432 <= AUXV_N (ls_rseq K) <= 464
/\ z_rand zsp K av ev + 16 <= z_strs K av ev
/\ z_argv K av ev 0 = z_strs K av ev
/\ z_strs K av ev + Z.of_nat (total_arg_bytes_nat av) + Z.of_nat (total_arg_bytes_nat ev) + 9 <= ztop
/\ ztop <= SP_HI
/\ SP_LO <= zsp <= SP_HI.
Proof using Hsp HK.
pose proof z_rand_strs. pose proof z_strs_top. pose proof zsp_lo. pose proof zsp_hi. pose proof top_hi.
pose proof AUXV_N_range. pose proof (n_items_mod2 av ev).
unfold z_argv. rewrite firstn_O. change (total_arg_bytes_nat []) with 0%nat.
unfold z_rand, z_auxv, z_envp in *. repeat split; lia.
Qed.
(* Native read_cstr checks each byte against TASK_SIZE, including strings
   read back from the launch stack.  Keep that bound with the layout proof. *)
Lemma argv_task_bound : forall k, (k < length av)%nat ->
bv_unsigned (Z_to_bv 64 (z_argv K av ev k))
+ Z.of_nat (length (nth k av [])) < TASK_SIZE.
Proof using Hsp HK.
intros k Hk.
pose proof (z_argv_fits k Hk) as HF.
assert (HB : z_strs K av ev <= z_argv K av ev k) by (unfold z_argv; lia).
pose proof layout_facts as HL.
unfold SP_LO, SP_HI, TASK_SIZE in *.
rewrite u_Z2bv by lia. lia.
Qed.
Lemma argv_no_nul : forall k, (k < length av)%nat -> ~ In NUL (nth k av []).
Proof using Hva. intros k Hk. apply valid_argv_str_nz; [exact Hva| exact Hk]. Qed.
Lemma envp_no_nul : forall k, (k < length ev)%nat -> ~ In NUL (nth k ev []).
Proof using Hve.
intros k Hk. destruct Hve as (_ & _ & _ & Hnz). rewrite Forall_forall in Hnz.
apply Hnz. apply nth_In. exact Hk.
Qed.
Lemma argv_str_len : forall k, (k < length av)%nat -> Z.of_nat (length (nth k av [])) <= 131071.
Proof using Hva. intros k Hk. apply valid_argv_str_len; [exact Hva| exact Hk]. Qed.
Lemma z_argv_bounds : forall k, (k < length av)%nat ->
z_strs K av ev <= z_argv K av ev k
/\ z_argv K av ev k + Z.of_nat (length (nth k av [])) + 1
<= z_strs K av ev + Z.of_nat (total_arg_bytes_nat av).
Proof using . intros k Hk. split; [unfold z_argv; lia| apply z_argv_end; exact Hk]. Qed.
Lemma z_envs_bounds : forall k, (k < length ev)%nat ->
z_strs K av ev + Z.of_nat (total_arg_bytes_nat av) <= z_envs K av ev k
/\ z_envs K av ev k + Z.of_nat (length (nth k ev [])) + 1 <= z_fn K av ev.
Proof using . intros k Hk. split; [unfold z_envs; lia| apply z_envs_end; exact Hk]. Qed.
Lemma stack_tail_end : z_strs K av ev + Z.of_nat (length (stack_tail K av ev)) = ztop.
Proof using .
unfold stack_tail. rewrite !length_app, !length_flatten_strings, repeat_length.
pose proof z_fn_end. unfold z_fn in *. cbn [length]. lia.
Qed.
Lemma envp_ptr_nonzero : forall k, (k < length ev)%nat ->
Z_to_bv 64 (z_envs K av ev k) <> Z_to_bv 64 0.
Proof using Hsp HK.
intros k Hk Heq. apply (f_equal bv_unsigned) in Heq.
pose proof (z_envs_bounds k Hk). pose proof layout_facts. unfold SP_LO, SP_HI, z_fn in *.
rewrite u_Z2bv in Heq by lia. change (bv_unsigned (Z_to_bv 64 0)) with 0 in Heq. lia.
Qed.
Lemma u_cat_string_base_K : bv_unsigned (cat_string_base (ls_top K) av ev (ls_fn K)) = z_strs K av ev.
Proof using Hsp HK.
unfold cat_string_base, string_base_addr. rewrite word_sub_nat.
pose proof layout_facts. pose proof (u64_range (ls_top K)). unfold z_strs, Lstr in *. unfold SP_LO, SP_HI in *.
rewrite u_Z2bv by lia. lia.
Qed.
Lemma u_argv_ptr_K : forall k, (k < length av)%nat ->
nth k (fst (string_addrs (cat_string_base (ls_top K) av ev (ls_fn K)) av)) (Z_to_bv 64 0) = Z_to_bv 64 (z_argv K av ev k).
Proof using Hsp HK.
intros k Hk. rewrite nth_string_addrs by exact Hk. rewrite word_add_nat, u_cat_string_base_K. reflexivity.
Qed.
Lemma u_envp_ptr_K : forall k, (k < length ev)%nat ->
nth k (fst (string_addrs (cat_env_base (ls_top K) av ev (ls_fn K)) ev)) (Z_to_bv 64 0) = Z_to_bv 64 (z_envs K av ev k).
Proof using Hsp HK.
intros k Hk. rewrite nth_string_addrs by exact Hk.
unfold cat_env_base. rewrite !word_add_nat, u_cat_string_base_K.
pose proof layout_facts. unfold SP_LO, SP_HI in *. rewrite u_Z2bv by lia. reflexivity.
Qed.
Variable xw : nat -> word.
Variable xd : nat -> list byte.
Local Abbreviation E := (E0 sp K av ev xw xd).
Lemma ew0 : bv_unsigned (ew E 0) = zsp. Proof using . reflexivity. Qed.
Lemma ew1 : bv_unsigned (ew E 1) = z_strs K av ev.
Proof using Hsp HK.
cbn [ew E0]. pose proof layout_facts as L. unfold SP_LO, SP_HI in *.
assert (E7 : z_argv K av ev 0 = z_strs K av ev) by (unfold z_argv; rewrite firstn_O; cbn; lia). rewrite E7.
rewrite u_Z2bv by lia. lia.
Qed.
Lemma ew2 : bv_unsigned (ew E 2) = z_strs K av ev + Z.of_nat (length (nth 0 av [])) + 1.
Proof using Hsp Hva HK.
cbn [ew E0]. pose proof argc_bounds. pose proof layout_facts as L.
pose proof (z_argv_end 0 ltac:(lia)).
replace (z_argv K av ev 1) with (z_argv K av ev 0 + Z.of_nat (length (nth 0 av [])) + 1)
by (unfold z_argv; rewrite (tab_firstn_S av 0) by lia; lia).
unfold z_argv in *. rewrite firstn_O in *. change (total_arg_bytes_nat []) with 0%nat in *.
unfold SP_LO, SP_HI in *. rewrite u_Z2bv by lia. lia.
Qed.
Lemma ew2' : (2 <= length av)%nat -> bv_unsigned (ew E 2) = z_argv K av ev 1.
Proof using Hsp Hva HK.
intros H2. rewrite ew2. unfold z_argv. rewrite (tab_firstn_S av 0) by lia.
rewrite firstn_O. change (total_arg_bytes_nat []) with 0%nat. lia.
Qed.
Lemma ew3 : bv_unsigned (ew E 3) = Z.of_nat (length av).
Proof using Hva. cbn [ew E0]. pose proof argc_bounds. apply u_Z2bv; lia. Qed.
Lemma ew4 : bv_unsigned (ew E 4) = z_envp zsp av.
Proof using Hsp HK.
cbn [ew E0]. pose proof layout_facts. unfold SP_LO, SP_HI in *. apply u_Z2bv; lia.
Qed.
Lemma ew5 : bv_unsigned (ew E 5) = z_auxv zsp av ev.
Proof using Hsp HK.
cbn [ew E0]. pose proof layout_facts. unfold SP_LO, SP_HI in *. apply u_Z2bv; lia.
Qed.
Lemma ew6 : bv_unsigned (ew E 6) = z_rand zsp K av ev.
Proof using Hsp HK.
cbn [ew E0]. pose proof layout_facts. unfold SP_LO, SP_HI in *. apply u_Z2bv; lia.
Qed.
Lemma ed0 : ed E 0 = nth 0 av [] ++ [NUL]. Proof using . reflexivity. Qed.
Lemma ed1 : ed E 1 = nth 1 av [] ++ [NUL]. Proof using . reflexivity. Qed.
End t.
Lemma bytes_at_eq_addr : forall m a b bs, a = b -> bytes_at m a bs -> bytes_at m b bs.
Proof. intros m a b bs -> H. exact H. Qed.
Lemma stm_in : forall (base : word) (bytes : list byte) j,
bv_unsigned base + Z.of_nat (length bytes) < 2^64 -> (j < length bytes)%nat ->
stack_to_mem base bytes (Z_to_bv 64 (bv_unsigned base + Z.of_nat j)) = nth_error bytes j.
Proof.
intros base bytes j Hnw Hj. pose proof (u64_range base). unfold stack_to_mem.
rewrite u_Z2bv by lia.
replace (bv_unsigned base <=? bv_unsigned base + Z.of_nat j) with true by (symmetry; apply Z.leb_le; lia).
replace (bv_unsigned base + Z.of_nat j - bv_unsigned base <? Z.of_nat (length bytes))
with true by (symmetry; apply Z.ltb_lt; lia).
replace (Z.to_nat (bv_unsigned base + Z.of_nat j - bv_unsigned base)) with j by lia. reflexivity.
Qed.
Lemma stm_below : forall (base : word) (bytes : list byte) x,
0 <= x < bv_unsigned base -> stack_to_mem base bytes (Z_to_bv 64 x) = None.
Proof.
intros base bytes x Hx. pose proof (u64_range base). unfold stack_to_mem.
rewrite u_Z2bv by lia. replace (bv_unsigned base <=? x) with false by (symmetry; apply Z.leb_gt; lia).
reflexivity.
Qed.
Lemma stm_above : forall (base : word) (bytes : list byte) x,
bv_unsigned base + Z.of_nat (length bytes) <= x < 2^64 -> stack_to_mem base bytes (Z_to_bv 64 x) = None.
Proof.
intros base bytes x Hx. pose proof (u64_range base). unfold stack_to_mem.
rewrite u_Z2bv by lia. replace (bv_unsigned base <=? x) with true by (symmetry; apply Z.leb_le; lia).
replace (x - bv_unsigned base <? Z.of_nat (length bytes)) with false by (symmetry; apply Z.ltb_ge; lia).
reflexivity.
Qed.
Section u.
Variable segs : list Segment.
Variable ph : PhdrInfo.
Variable inp : ProcInput.
Variable mbase : word.
Variable sp brk : word.
Variable draw : EntryDraw.
Variable pc : N.
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv (in_argv inp).
Hypothesis Hve : valid_envp (in_envp inp).
Hypothesis Hvl : valid_launch inp.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk mbase draw) inp.
Local Abbreviation av := (in_argv inp).
Local Abbreviation ev := (in_envp inp).
Local Abbreviation fn := (in_execfn inp).
Local Abbreviation rseq := (kb_rseq (in_kernel inp)).
Local Abbreviation top := (ed_top draw).
Local Abbreviation K := (lshape_of inp draw).
Local Abbreviation la := (launch_auxv inp sp mbase).
Local Abbreviation entry := (Z_to_bv 64 (Z.of_N pc)).
Local Abbreviation zsp := (bv_unsigned sp).
Local Abbreviation bsb := (entry_stack_image inp mbase ph entry sp draw).
Local Abbreviation m0 := (wrap_mem inp mbase ph entry sp draw).
Local Abbreviation ar := (at_random_ptr sp rseq av ev).
Local Abbreviation ae := (at_execfn_ptr top fn).
Local Abbreviation argv_ptrs := (fst (string_addrs (cat_string_base top av ev fn) av)).
Local Abbreviation envp_ptrs := (fst (string_addrs (cat_env_base top av ev fn) ev)).
Local Abbreviation pad := (block_pad_len rseq sp top av ev fn).
Lemma HK : lfits sp K av ev. Proof using Hlau. exact (lfits_launch inp mbase sp brk draw Hlau). Qed.
Lemma bsb_decomp : bsb =
word_le8 (len_word av) ++ flat_map word_le8 argv_ptrs ++ word_le8 (Z_to_bv 64 0)
++ flat_map word_le8 envp_ptrs ++ word_le8 (Z_to_bv 64 0)
++ flat_map word_le8 (auxv_words (auxv_entries la ph entry (in_uid inp) (in_gid inp) (in_hwcap inp) ar ae))
++ repeat (Z_to_bv 8 0) (8 * (block_items av ev mod 2))
++ rand_bytes draw ++ repeat (Z_to_bv 8 0) pad ++ stack_tail K av ev.
Proof using .
unfold entry_stack_image, build_stack_bytes, cat_env_base, cat_string_base, auxv_bytes, stack_tail, rand_bytes.
cbv zeta. rewrite (string_addrs_pair av). cbv beta iota.
rewrite (string_addrs_pair ev). cbv beta iota.
rewrite build_auxv_words. rewrite <- !app_assoc. reflexivity.
Qed.
Lemma len_bsb : Z.of_nat (length bsb) = bv_unsigned top - zsp.
Proof using Hlau. exact (length_entry_stack_image_launch Sv48 inp mbase ph entry sp brk draw Hlau). Qed.
Lemma bsb_nw : zsp + Z.of_nat (length bsb) < 2^64.
Proof using Hlau. exact (entry_stack_image_no_wrap Sv48 inp mbase ph entry sp brk draw Hlau). Qed.
Lemma m0_image : bytes_at m0 zsp bsb.
Proof using Hlau.
intros j Hj. pose proof bsb_nw as HB. unfold wrap_mem. rewrite (stm_in sp bsb j HB Hj).
destruct (nth_error _ j) eqn:Hn; [reflexivity|].
exfalso. apply nth_error_None in Hn. lia.
Qed.
Lemma m0_zero : forall x, zsp - stack_window_depth <= x < zsp -> m0 (Z_to_bv 64 x) = Some (Z_to_bv 8 0).
Proof using Hlau Hsp Hvl.
intros x Hx. pose proof (stack_window_lo_valid inp sp brk mbase draw Hvl Hlau) as HW.
pose proof stack_window_depth_val as HD. pose proof stack_max_size_val as HS.
unfold stack_window_reach, stack_window_depth in *.
pose proof (proj1 Hsp) as HL. unfold sp_window_lo in HL. pose proof (u64_range sp).
unfold wrap_mem. rewrite stm_below by lia. rewrite u_Z2bv by lia.
replace (stack_window_lo (in_kernel inp) mbase draw <=? x) with true by (symmetry; apply Z.leb_le; lia).
replace (x <? zsp) with true by (symmetry; apply Z.ltb_lt; lia).
reflexivity.
Qed.
Lemma m0_below : forall x, 0 <= x < zsp - stack_max_size -> m0 (Z_to_bv 64 x) = None.
Proof using Hlau.
intros x Hx. pose proof stack_max_size_val. pose proof (u64_range sp).
apply (wrap_mem_below Sv48 inp mbase ph entry sp brk draw _ Hlau). rewrite u_Z2bv by lia. lia.
Qed.
Lemma z_auxv_struct : z_auxv zsp av ev = zsp + 8 * n_items av ev.
Proof using . unfold z_auxv, z_envp, n_items. lia. Qed.
Lemma gap_len : Z.of_nat (8 * (block_items av ev mod 2)) = 8 * (n_items av ev mod 2).
Proof using . unfold block_items, n_items. rewrite Nat2Z.inj_mul, Nat2Z.inj_mod, !Nat2Z.inj_add. reflexivity. Qed.
Lemma pad_len_eq : Z.of_nat pad = z_strs K av ev - (z_rand zsp K av ev + 16).
Proof using Hlau.
pose proof HK as [H1 _]. unfold block_pad_len. rewrite z_rand_head in *.
unfold z_strs, Lstr, lshape_of in *; cbn [ls_top ls_fn ls_rseq] in *. rewrite Z2Nat.id by lia. lia.
Qed.
Local Tactic Notation "m0_piece" int_or_var(k) :=
pose proof m0_image as H; rewrite bsb_decomp in H; do k (apply bytes_at_app_r in H).
Lemma m0_argc : bytes_at m0 zsp (word_le8 (len_word av)).
Proof using Hlau. pose proof m0_image as H; rewrite bsb_decomp in H. exact (bytes_at_app_l _ _ _ _ H). Qed.
Lemma m0_argv_ptrs : bytes_at m0 (zsp + 8) (flat_map word_le8 argv_ptrs).
Proof using Hlau. m0_piece 1. apply bytes_at_app_l in H. rewrite length_n_to_le_8 in H. exact H. Qed.
Lemma m0_argv_null : bytes_at m0 (z_envp zsp av - 8) (word_le8 (Z_to_bv 64 0)).
Proof using Hlau.
m0_piece 2. apply bytes_at_app_l in H.
rewrite length_n_to_le_8, length_flat_map_le8, length_string_addrs_fst in H.
eapply bytes_at_eq_addr; [|exact H]. unfold z_envp. lia.
Qed.
Lemma m0_envp_ptrs : bytes_at m0 (z_envp zsp av) (flat_map word_le8 envp_ptrs).
Proof using Hlau.
m0_piece 3. apply bytes_at_app_l in H.
rewrite !length_n_to_le_8, length_flat_map_le8, length_string_addrs_fst in H.
eapply bytes_at_eq_addr; [|exact H]. unfold z_envp. lia.
Qed.
Lemma m0_envp_null : bytes_at m0 (z_auxv zsp av ev - 8) (word_le8 (Z_to_bv 64 0)).
Proof using Hlau.
m0_piece 4. apply bytes_at_app_l in H.
rewrite !length_n_to_le_8, !length_flat_map_le8, !length_string_addrs_fst in H.
eapply bytes_at_eq_addr; [|exact H]. unfold z_auxv, z_envp. lia.
Qed.
Definition auxv_wordlist : list word :=
auxv_words (auxv_entries la ph entry (in_uid inp) (in_gid inp) (in_hwcap inp) ar ae).
Lemma length_auxv_wordlist : 8 * Z.of_nat (length auxv_wordlist) = AUXV_N rseq.
Proof using . unfold auxv_wordlist, auxv_entries, launch_auxv. cbn [la_rseq]. destruct rseq; reflexivity. Qed.
Lemma m0_auxv : bytes_at m0 (z_auxv zsp av ev) (flat_map word_le8 auxv_wordlist).
Proof using Hlau.
m0_piece 5. apply bytes_at_app_l in H.
rewrite !length_n_to_le_8, !length_flat_map_le8, !length_string_addrs_fst in H.
eapply bytes_at_eq_addr; [|exact H]. unfold z_auxv, z_envp. lia.
Qed.
Lemma z_rand_word : z_rand zsp K av ev = zsp + 8 * n_items av ev + AUXV_N rseq + 8 * (n_items av ev mod 2).
Proof using . unfold z_rand, z_auxv, z_envp, n_items, lshape_of; cbn [ls_rseq]. lia. Qed.
Lemma auxv_tail_split : skipn 50 auxv_wordlist = auxv_tail_words K.
Proof using .
unfold auxv_wordlist, auxv_entries, launch_auxv, auxv_tail_words, lshape_of; cbn [la_rseq ls_rseq ls_top ls_fn].
destruct (kb_rseq (in_kernel inp)); reflexivity.
Qed.
Lemma m0_auxv_tail : bytes_at m0 (z_auxv zsp av ev + 400) (auxv_tail_bytes K).
Proof using Hlau.
pose proof m0_auxv as H. rewrite <- (firstn_skipn 50 auxv_wordlist) in H. rewrite flat_map_app in H.
apply bytes_at_app_r in H. rewrite auxv_tail_split in H.
assert (HL : (50 <= length auxv_wordlist)%nat).
{ pose proof length_auxv_wordlist. unfold AUXV_N in *. destruct (kb_rseq (in_kernel inp)); lia. }
rewrite length_flat_map_le8, firstn_length_le in H by exact HL.
eapply bytes_at_eq_addr; [|exact H]. lia.
Qed.
Lemma m0_rand : bytes_at m0 (z_rand zsp K av ev) (rand_bytes draw).
Proof using Hlau.
pose proof length_auxv_wordlist as HA. unfold auxv_wordlist in HA.
m0_piece 7. apply bytes_at_app_l in H.
rewrite !length_n_to_le_8, !length_flat_map_le8, !length_string_addrs_fst, !repeat_length in H.
eapply bytes_at_eq_addr; [|exact H].
rewrite gap_len, z_rand_word. unfold n_items. lia.
Qed.
Lemma m0_tail : bytes_at m0 (z_strs K av ev) (stack_tail K av ev).
Proof using Hlau.
pose proof length_auxv_wordlist as HA. unfold auxv_wordlist in HA.
m0_piece 9.
rewrite !length_n_to_le_8, !length_flat_map_le8, !length_string_addrs_fst, length_rand_bytes, !repeat_length in H.
eapply bytes_at_eq_addr; [|exact H].
rewrite gap_len, pad_len_eq, z_rand_word. unfold n_items. lia.
Qed.
Lemma m0_argv_strs : bytes_at m0 (z_strs K av ev) (flatten_strings av).
Proof using Hlau. pose proof m0_tail as H. unfold stack_tail in H. exact (bytes_at_app_l _ _ _ _ H). Qed.
Lemma m0_envp_strs : bytes_at m0 (z_strs K av ev + Z.of_nat (total_arg_bytes_nat av)) (flatten_strings ev).
Proof using Hlau.
pose proof m0_tail as H. unfold stack_tail in H. apply bytes_at_app_r in H. apply bytes_at_app_l in H.
rewrite length_flatten_strings in H. exact H.
Qed.
Lemma u_cat_string_base' : bv_unsigned (cat_string_base top av ev fn) = z_strs K av ev.
Proof using Hlau.
rewrite (u_cat_string_base Sv48 inp mbase sp brk draw Hlau). unfold z_strs, Lstr, lshape_of; cbn [ls_top ls_fn]. lia.
Qed.
Lemma u_argv_ptr : forall k, (k < length av)%nat ->
nth k argv_ptrs (Z_to_bv 64 0) = Z_to_bv 64 (z_argv K av ev k).
Proof using Hlau.
intros k Hk. rewrite nth_string_addrs by exact Hk.
rewrite word_add_nat, u_cat_string_base'. reflexivity.
Qed.
Lemma u_envp_ptr : forall k, (k < length ev)%nat ->
nth k envp_ptrs (Z_to_bv 64 0) = Z_to_bv 64 (z_envs K av ev k).
Proof using Hlau Hsp Hva Hve.
intros k Hk. rewrite nth_string_addrs by exact Hk.
unfold cat_env_base. rewrite !word_add_nat, u_cat_string_base'.
pose proof (layout_facts sp av ev K Hsp HK). unfold SP_LO, SP_HI in *.
rewrite u_Z2bv by lia. reflexivity.
Qed.
Lemma m0_argv_ptr : forall k, (k < length av)%nat ->
bytes_at m0 (zsp + 8 + 8 * Z.of_nat k) (word_le8 (Z_to_bv 64 (z_argv K av ev k))).
Proof using Hlau.
intros k Hk. rewrite <- u_argv_ptr by exact Hk. apply bytes_at_le8_nth; [exact m0_argv_ptrs|].
rewrite length_string_addrs_fst. exact Hk.
Qed.
Lemma m0_envp_ptr : forall k, (k < length ev)%nat ->
bytes_at m0 (z_envp zsp av + 8 * Z.of_nat k) (word_le8 (Z_to_bv 64 (z_envs K av ev k))).
Proof using Hlau Hsp Hva Hve.
intros k Hk. rewrite <- u_envp_ptr by exact Hk. apply bytes_at_le8_nth; [exact m0_envp_ptrs|].
rewrite length_string_addrs_fst. exact Hk.
Qed.
Lemma m0_argv_str : forall k, (k < length av)%nat ->
bytes_at m0 (z_argv K av ev k) (nth k av [] ++ [NUL]).
Proof using Hlau. intros k Hk. unfold z_argv. apply bytes_at_strings_nth; [exact m0_argv_strs| exact Hk]. Qed.
Lemma m0_envp_str : forall k, (k < length ev)%nat ->
bytes_at m0 (z_envs K av ev k) (nth k ev [] ++ [NUL]).
Proof using Hlau.
intros k Hk. unfold z_envs. apply bytes_at_strings_nth; [exact m0_envp_strs| exact Hk].
Qed.
Lemma m0_auxv_word : forall e, (8 * Z.of_nat e < AUXV_N rseq) ->
bytes_at m0 (z_auxv zsp av ev + 8 * Z.of_nat e) (word_le8 (nth e auxv_wordlist (Z_to_bv 64 0))).
Proof using Hlau.
intros e He. apply bytes_at_le8_nth; [exact m0_auxv|]. pose proof length_auxv_wordlist. lia.
Qed.
Lemma at_random_ptr_val : ar = Z_to_bv 64 (z_rand zsp K av ev).
Proof using .
unfold at_random_ptr. rewrite word_add_nat. f_equal. rewrite z_rand_head.
unfold lshape_of; cbn [ls_rseq].
pose proof (head_size_eq rseq av ev). pose proof (n_items_mod2 av ev).
assert (0 <= AUXV_N rseq) by (unfold AUXV_N; destruct rseq; lia).
unfold n_items in *. lia.
Qed.
Lemma init_argv_ptr_rdn : forall k, (k < length av)%nat ->
rdn segs m0 (Z_to_bv 64 (zsp + 8 + 8 * Z.of_nat k)) 8 = Some (word_le8 (Z_to_bv 64 (z_argv K av ev k))).
Proof using Hlau. intros k Hk. apply (bytes_at_rdn segs m0 _ (word_le8 _)). apply m0_argv_ptr. exact Hk. Qed.
Lemma init_argv_cstr_rdn : forall k, (k < length av)%nat ->
rdn segs m0 (Z_to_bv 64 (z_argv K av ev k)) (length (nth k av []) + 1) = Some (nth k av [] ++ [NUL]).
Proof using Hlau.
intros k Hk. replace (length (nth k av []) + 1)%nat with (length (nth k av [] ++ [NUL]))
by (rewrite length_app; reflexivity).
apply bytes_at_rdn. apply m0_argv_str. exact Hk.
Qed.
Lemma init_envp_ptr_rdn : forall k, (k < length ev)%nat ->
rdn segs m0 (Z_to_bv 64 (z_envp zsp av + 8 * Z.of_nat k)) 8
= Some (word_le8 (Z_to_bv 64 (z_envs K av ev k))).
Proof using Hlau Hsp Hva Hve. intros k Hk. apply (bytes_at_rdn segs m0 _ (word_le8 _)). apply m0_envp_ptr. exact Hk. Qed.
Lemma init_envp_null_rdn :
rdn segs m0 (Z_to_bv 64 (z_envp zsp av + 8 * Z.of_nat (length ev))) 8 = Some (word_le8 (Z_to_bv 64 0)).
Proof using Hlau.
replace (z_envp zsp av + 8 * Z.of_nat (length ev)) with (z_auxv zsp av ev - 8) by (unfold z_auxv; lia).
apply (bytes_at_rdn segs m0 _ (word_le8 _)). apply m0_envp_null.
Qed.
Lemma init_envp_cstr_rdn : forall k, (k < length ev)%nat ->
rdn segs m0 (Z_to_bv 64 (z_envs K av ev k)) (length (nth k ev []) + 1) = Some (nth k ev [] ++ [NUL]).
Proof using Hlau.
intros k Hk. replace (length (nth k ev []) + 1)%nat with (length (nth k ev [] ++ [NUL]))
by (rewrite length_app; reflexivity).
apply bytes_at_rdn. apply m0_envp_str. exact Hk.
Qed.
Variable W : Z.
Hypothesis HW : 0 < W <= stack_window_depth.
Lemma regions_wf_stack : forall two rs, regions_wf (stack_regions ph (Z.of_N pc) W two rs) = true.
Proof using HW.
intros two rs. unfold stack_regions. cbn [regions_wf].
replace (region_wf (R_free W)) with true.
2:{ symmetry. unfold region_wf, R_free, chunk_inside, c_len, cv_len;
cbn [r_lo r_hi r_wlo r_whi r_chunks forallb c_off c_val].
rewrite !andb_true_iff, !orb_true_iff, !Z.leb_le. rewrite stack_window_depth_val in HW. lia. }
destruct two, rs; reflexivity.
Qed.
Variable xw : nat -> word.
Variable xd : nat -> list byte.
Hypothesis Hxd : xd UID_DATOM = uid_bytes (in_uid inp).
Hypothesis Hxh : xd HWCAP_DATOM = hwcap_bytes (in_hwcap inp).
Hypothesis Hxr : xd RAND_DATOM = rand_bytes draw.
Hypothesis Hxg : xd GID_DATOM = gid_bytes (in_gid inp).
Hypothesis Hxla : forall d, (LA_DATOM <= d < LA_DATOM + 10)%nat -> xd d = la_bytes la d.
Hypothesis Hxf : xd EXECFN_DATOM = execfn_bytes top fn.
Local Abbreviation E := (E0 sp K av ev xw xd).
Lemma ed_uid : ed E UID_DATOM = word_le8 (in_uid inp).
Proof using Hxd. cbn [ed E0]. exact Hxd. Qed.
Lemma ed_hwcap : ed E HWCAP_DATOM = word_le8 (in_hwcap inp).
Proof using Hxh. cbn [ed E0]. exact Hxh. Qed.
Lemma ed_rand : ed E RAND_DATOM = rand_bytes draw.
Proof using Hxr. cbn [ed E0]. exact Hxr. Qed.
Lemma ed_gid : ed E GID_DATOM = word_le8 (in_gid inp).
Proof using Hxg. cbn [ed E0]. exact Hxg. Qed.
Lemma ed_execfn : ed E EXECFN_DATOM = word_le8 ae.
Proof using Hxf. cbn [ed E0]. exact Hxf. Qed.
Lemma ed_la : forall d, (LA_DATOM <= d < LA_DATOM + 10)%nat ->
ed E d = word_le8 (nth (d - LA_DATOM) (la_words la) (Z_to_bv 64 0)).
Proof using Hxla.
intros d Hd. pose proof Hd as Hd'. unfold LA_DATOM in Hd'. do 2 (destruct d as [|d]; [lia|]).
cbn [ed E0]. rewrite Hxla by exact Hd. unfold la_bytes. reflexivity.
Qed.
Lemma ew6_word : ew E 6 = ar.
Proof using . rewrite at_random_ptr_val. reflexivity. Qed.
Lemma chunk_ok_word : forall m base off v (w : word),
sv_denot E v = w -> bytes_at m (base + off) (word_le8 w) ->
chunk_ok segs E m base (mkChunk off (CVal 8 v)).
Proof using .
intros m base off v w Hv Hb i Hi. cbn [c_off c_val c_len cv_len cbyte] in Hi |- *.
exists (byte_of_word w i). split; [rewrite Hv; reflexivity|].
replace i with (Z.of_nat (Z.to_nat i)) by lia.
rewrite (bytes_at_mbyte segs m (base + off) (word_le8 w) (Z.to_nat i) Hb)
by (rewrite length_n_to_le_8; lia).
apply word_le8_nth. lia.
Qed.
Lemma chunk_ok_zero : forall m base off len,
(forall i, 0 <= i < len -> m (Z_to_bv 64 (base + off + i)) = Some (Z_to_bv 8 0)) ->
chunk_ok segs E m base (mkChunk off (CZero len)).
Proof using .
intros m base off len H i Hi. cbn [c_off c_val c_len cv_len cbyte] in Hi |- *.
exists (Z_to_bv 8 0). split; [reflexivity|]. unfold mbyte. rewrite H by exact Hi. reflexivity.
Qed.
Lemma chunk_ok_data1 : forall m base off d s,
bytes_at m (base + off) [nth s (ed E d) NUL] -> (s < length (ed E d))%nat ->
chunk_ok segs E m base (mkChunk off (CData d (Z.of_nat s) 1)).
Proof using .
intros m base off d s Hb Hs i Hi. cbn [c_off c_val c_len cv_len cbyte] in Hi |- *.
exists (nth s (ed E d) NUL). split.
- replace (Z.to_nat (Z.of_nat s + i)) with s by lia. apply nth_error_nth'. exact Hs.
- replace i with (Z.of_nat 0) by lia. apply (bytes_at_mbyte segs m (base + off) [nth s (ed E d) NUL] 0 Hb).
cbn. lia.
Qed.
Lemma chunk_ok_data8 : forall m base off d (w : word),
ed E d = word_le8 w -> bytes_at m (base + off) (word_le8 w) ->
chunk_ok segs E m base (mkChunk off (CData d 0 8)).
Proof using .
intros m base off d w Hd Hb i Hi. cbn [c_off c_val c_len cv_len cbyte] in Hi |- *.
rewrite Hd. exists (byte_of_word w i). split.
- rewrite Z.add_0_l. replace (Z.to_nat i) with (Z.to_nat i) by reflexivity.
rewrite word_le8_nth by lia. f_equal. f_equal. lia.
- replace i with (Z.of_nat (Z.to_nat i)) by lia.
rewrite (bytes_at_mbyte segs m (base + off) (word_le8 w) (Z.to_nat i) Hb)
by (rewrite length_n_to_le_8; lia).
apply word_le8_nth. lia.
Qed.
Lemma chunk_ok_data : forall m base off d bs,
ed E d = bs -> bytes_at m (base + off) bs ->
chunk_ok segs E m base (mkChunk off (CData d 0 (Z.of_nat (length bs)))).
Proof using .
intros m base off d bs Hd Hb i Hi. cbn [c_off c_val c_len cv_len cbyte] in Hi |- *.
rewrite Hd, Z.add_0_l.
destruct (nth_error bs (Z.to_nat i)) as [b|] eqn:Hn;
[| exfalso; apply nth_error_None in Hn; lia].
exists b. split; [reflexivity|].
replace i with (Z.of_nat (Z.to_nat i)) by lia.
rewrite (bytes_at_mbyte segs m (base + off) bs (Z.to_nat i) Hb) by lia. exact Hn.
Qed.
Local Abbreviation LF := (layout_facts sp av ev K Hsp HK).
Lemma region_ok_free : region_ok segs E m0 (R_free W).
Proof using HW Hlau Hsp Hvl.
unfold region_ok, R_free; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val]. rewrite ew0.
pose proof (zsp_lo sp Hsp). pose proof (zsp_hi sp Hsp). unfold SP_LO, SP_HI in *.
pose proof stack_window_depth_val.
split; [lia|]. split; [lia|]. split.
- intros o Ho. unfold writable_at, wview. rewrite m0_zero by lia. discriminate.
- constructor; [|constructor]. apply chunk_ok_zero. intros i Hi. apply m0_zero. lia.
Qed.
Lemma sv_denot_SOff0 : forall n, sv_denot E (SOff n 0) = ew E n.
Proof using . intros n. cbn. rewrite Z.add_0_r. apply Z_to_bv_bv_unsigned. Qed.
Lemma region_ok_hdr : forall two : bool,
(if two then 2 <= length av else True)%nat -> region_ok segs E m0 (R_hdr two).
Proof using Hlau Hsp Hva.
intros two Htwo.
unfold region_ok, R_hdr; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val]. rewrite ew0.
pose proof (zsp_lo sp Hsp). pose proof (zsp_hi sp Hsp). unfold SP_LO, SP_HI in *. pose proof (argc_bounds av Hva).
split; [lia|]. split; [destruct two; lia|]. split; [intros o Ho; lia|].
constructor; [|constructor].
- apply (chunk_ok_word _ _ _ _ (len_word av)).
+ rewrite sv_denot_SOff0. apply bv_eq. rewrite (ew3 sp av ev K Hva). unfold len_word. symmetry. apply u_Z2bv; lia.
+ rewrite Z.add_0_r. exact m0_argc.
- apply (chunk_ok_word _ _ _ _ (Z_to_bv 64 (z_argv K av ev 0))).
+ rewrite sv_denot_SOff0. reflexivity.
+ replace (zsp + 8) with (zsp + 8 + 8 * Z.of_nat 0) by lia. apply m0_argv_ptr. lia.
- destruct two; [|constructor]. constructor; [|constructor].
apply (chunk_ok_word _ _ _ _ (Z_to_bv 64 (z_argv K av ev 1))).
+ rewrite sv_denot_SOff0. reflexivity.
+ replace (zsp + 16) with (zsp + 8 + 8 * Z.of_nat 1) by lia. apply m0_argv_ptr. lia.
Qed.
Lemma region_ok_argvnull : region_ok segs E m0 R_argvnull.
Proof using Hlau Hsp Hva.
unfold region_ok, R_argvnull; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
rewrite (ew4 sp av ev K Hsp HK).
pose proof LF. pose proof (argc_bounds av Hva). unfold SP_LO, SP_HI in *.
split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
constructor; [|constructor].
apply (chunk_ok_word _ _ _ _ (Z_to_bv 64 0)); [reflexivity|].
replace (z_envp zsp av + -8) with (z_envp zsp av - 8) by lia. exact m0_argv_null.
Qed.
Lemma region_ok_envnull : region_ok segs E m0 R_envnull.
Proof using Hlau Hsp Hva Hve.
unfold region_ok, R_envnull; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
rewrite (ew5 sp av ev K Hsp HK).
pose proof LF. pose proof (argc_bounds av Hva). pose proof (envc_bound ev Hve). unfold SP_LO, SP_HI in *.
split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
constructor; [|constructor].
apply (chunk_ok_word _ _ _ _ (Z_to_bv 64 0)); [reflexivity|].
replace (z_auxv zsp av ev + -8) with (z_auxv zsp av ev - 8) by lia. exact m0_envp_null.
Qed.
Local Ltac auxv_chunks_tac MW WL E6 EL :=
repeat match goal with
| |- Forall _ [] => constructor
| |- Forall _ (mkChunk ?off (CData ?d _ _) :: _) =>
constructor;
[ apply (chunk_ok_data8 _ _ _ _ (nth (Z.to_nat (off / 8)) WL (Z_to_bv 64 0)));
[ first [ rewrite ed_uid; reflexivity | rewrite ed_gid; reflexivity | rewrite ed_hwcap; reflexivity
| rewrite ed_execfn; reflexivity
| rewrite (EL d) by (unfold LA_DATOM; lia); reflexivity ]
| replace (z_auxv zsp av ev + off) with (z_auxv zsp av ev + 8 * Z.of_nat (Z.to_nat (off / 8)))
by (clear; cbn; lia);
apply MW; clear; cbn; lia ]
| ]
| |- Forall _ (mkChunk ?off _ :: _) =>
constructor;
[ apply (chunk_ok_word _ _ _ _ (nth (Z.to_nat (off / 8)) WL (Z_to_bv 64 0)));
[ | replace (z_auxv zsp av ev + off) with (z_auxv zsp av ev + 8 * Z.of_nat (Z.to_nat (off / 8)))
by (clear; cbn; lia);
apply MW; clear; cbn; lia ]
| ]
end;
try reflexivity;
try (rewrite sv_denot_SOff0, E6; reflexivity).
Lemma region_ok_auxv : region_ok segs E m0 (R_auxv ph (Z.of_N pc)).
Proof using Hlau Hsp Hva Hve Hxd Hxh Hxg Hxla Hxf.
unfold region_ok, R_auxv; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
rewrite (ew5 sp av ev K Hsp HK).
pose proof LF as L. pose proof (argc_bounds av Hva). pose proof (envc_bound ev Hve). unfold SP_LO, SP_HI in *.
assert (HAU : AUXV_N (ls_rseq K) = AUXV_N rseq) by reflexivity.
assert (432 <= AUXV_N rseq) by (unfold AUXV_N; destruct rseq; lia).
split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
pose proof m0_auxv_word as MW. unfold auxv_wordlist, auxv_entries, launch_auxv in MW.
cbn [la_rseq] in MW. pose proof ew6_word as E6. pose proof ed_la as EL.
unfold auxv_chunks0.
revert MW E6. destruct (kb_rseq (in_kernel inp)); intros MW E6;
match type of MW with forall e, _ -> bytes_at _ _ (word_le8 (nth e ?L _)) => set (WL := L) in MW end;
auxv_chunks_tac MW WL E6 EL.
Qed.
Lemma region_ok_auxvT : region_ok segs E m0 (R_auxvT rseq).
Proof using Hlau Hsp Hva Hve Hxd Hxh Hxg Hxla Hxf.
unfold region_ok, R_auxvT; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
rewrite (ew5 sp av ev K Hsp HK).
pose proof LF as L. pose proof (argc_bounds av Hva). pose proof (envc_bound ev Hve). unfold SP_LO, SP_HI in *.
assert (HAU : AUXV_N (ls_rseq K) = AUXV_N rseq) by reflexivity.
split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
pose proof m0_auxv_word as MW. unfold auxv_wordlist, auxv_entries, launch_auxv in MW.
cbn [la_rseq] in MW. pose proof ew6_word as E6. pose proof ed_la as EL.
unfold auxv_chunksT, AUXV_N in *.
revert MW E6. destruct (kb_rseq (in_kernel inp)); intros MW E6;
match type of MW with forall e, _ -> bytes_at _ _ (word_le8 (nth e ?L _)) => set (WL := L) in MW end;
cbn [app]; auxv_chunks_tac MW WL E6 EL.
Qed.
Lemma region_ok_rand : region_ok segs E m0 R_rand.
Proof using Hlau Hsp Hxr.
unfold region_ok, R_rand; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
rewrite (ew6 sp av ev K Hsp HK).
pose proof LF. unfold SP_LO, SP_HI in *.
split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
constructor; [|constructor].
change 16 with (Z.of_nat (length (rand_bytes draw))). apply chunk_ok_data; [exact ed_rand|].
rewrite Z.add_0_r. exact m0_rand.
Qed.
Lemma region_ok_argv0 : region_ok segs E m0 R_argv0.
Proof using Hlau Hsp Hva.
unfold region_ok, R_argv0; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
rewrite (ew1 sp av ev K Hsp HK).
pose proof LF. pose proof (argc_bounds av Hva). unfold SP_LO, SP_HI in *.
pose proof (z_argv_end av ev K 0 ltac:(lia)). pose proof (z_strs_top av ev K).
split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
constructor; [|constructor].
change (CData 0 0 1) with (CData 0 (Z.of_nat 0) 1). apply chunk_ok_data1.
- rewrite ed0, Z.add_0_r. intros j Hj. cbn in Hj.
pose proof (m0_argv_str 0 ltac:(lia)) as Hs. unfold z_argv in Hs. rewrite firstn_O in Hs.
change (total_arg_bytes_nat []) with 0%nat in Hs. rewrite Z.add_0_r in Hs.
rewrite (Hs j) by (rewrite length_app; cbn; lia).
destruct j; [|lia]. destruct (nth 0 av [] ++ [NUL]) eqn:Hn; [|reflexivity].
exfalso. destruct (nth 0 av []); discriminate.
- rewrite ed0, length_app. cbn. lia.
Qed.
Lemma region_ok_argv1 : (2 <= length av)%nat -> region_ok segs E m0 R_argv1.
Proof using Hlau Hsp Hva.
intros H2.
unfold region_ok, R_argv1; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
rewrite (ew2' sp av ev K Hsp Hva HK xw xd H2).
pose proof LF. unfold SP_LO, SP_HI in *.
pose proof (z_argv_end av ev K 1 ltac:(lia)). pose proof (z_strs_top av ev K).
assert (Hz0 : z_strs K av ev <= z_argv K av ev 1) by (unfold z_argv; lia).
split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
constructor; [|constructor].
change (CData 1 0 1) with (CData 1 (Z.of_nat 0) 1). apply chunk_ok_data1.
- rewrite ed1, Z.add_0_r. intros j Hj. cbn in Hj.
pose proof (m0_argv_str 1 ltac:(lia)) as Hs.
rewrite (Hs j) by (rewrite length_app; cbn; lia).
destruct j; [|lia]. destruct (nth 1 av [] ++ [NUL]) eqn:Hn; [|reflexivity].
exfalso. destruct (nth 1 av []); discriminate.
- rewrite ed1, length_app. cbn. lia.
Qed.
Lemma pairwise_disjoint_stack : forall two : bool,
(if two then 2 <= length av else True)%nat ->
pairwise_disjoint E (stack_regions ph (Z.of_N pc) W two rseq).
Proof using HW Hlau Hsp Hva Hve.
intros two Htwo.
pose proof LF as L. pose proof (argc_bounds av Hva) as HA. pose proof (envc_bound ev Hve) as HE.
assert (HAU : AUXV_N (ls_rseq K) = AUXV_N rseq) by reflexivity.
pose proof (z_argv_end av ev K 0 ltac:(lia)) as HZ0. pose proof (ew2 sp av ev K Hsp Hva HK xw xd) as E2.
pose proof (z_strs_top av ev K) as HT. pose proof stack_window_depth_val.
assert (E2' : two = true -> bv_unsigned (ew E 2) + Z.of_nat (length (nth 1 av [])) + 1
<= z_strs K av ev + Z.of_nat (total_arg_bytes_nat av)).
{ intros ->. rewrite (ew2' sp av ev K Hsp Hva HK xw xd Htwo). apply z_argv_end. lia. }
unfold stack_regions. destruct two; cbn [pairwise_disjoint all_disjoint app]; unfold extent_disjoint;
cbn [r_base r_lo r_hi R_free R_hdr R_argvnull R_envnull R_auxv R_auxvT R_rand R_argv0 R_argv1 base_val];
rewrite ?ew0, ?(ew1 sp av ev K Hsp HK), ?(ew3 sp av ev K Hva), ?(ew4 sp av ev K Hsp HK),
?(ew5 sp av ev K Hsp HK), ?(ew6 sp av ev K Hsp HK) in *.
- specialize (E2' eq_refl). repeat split; lia.
- repeat split; lia.
Qed.
Lemma stack_regions_lo : forall two r, In r (stack_regions ph (Z.of_N pc) W two rseq) ->
img_limit <= base_val E (r_base r) + r_lo r.
Proof using HW Hlau Hsp Hva.
intros two r Hin.
pose proof LF as L. pose proof (argc_bounds av Hva) as HA. pose proof (ew2 sp av ev K Hsp Hva HK xw xd) as E2.
pose proof stack_window_depth_val.
unfold img_limit, SP_LO, SP_HI in *.
unfold stack_regions in Hin. cbn [In app] in Hin.
repeat match type of Hin with
| _ \/ _ => destruct Hin as [<-|Hin]
| In _ (if ?b then _ else _) => destruct b; cbn [In] in Hin
| False => destruct Hin
end;
cbn [r_base r_lo R_free R_hdr R_argvnull R_envnull R_auxv R_auxvT R_rand R_argv0 R_argv1 base_val];
rewrite ?ew0, ?(ew1 sp av ev K Hsp HK), ?(ew3 sp av ev K Hva), ?(ew4 sp av ev K Hsp HK),
?(ew5 sp av ev K Hsp HK), ?(ew6 sp av ev K Hsp HK); lia.
Qed.
Lemma region_ok_img : forall r, img_region_ok segs r = true -> region_ok segs E m0 r.
Proof using Hlau Hsp.
intros r H. unfold img_region_ok in H.
destruct (r_base r) as [n|] eqn:Hb; [discriminate|].
apply andb_prop in H as [H Hc]. apply andb_prop in H as [H Hw]. apply andb_prop in H as [H Hwf].
apply andb_prop in H as [Hlo Hhi]. apply Z.leb_le in Hlo. apply Z.leb_le in Hhi.
apply region_wf_facts in Hwf as (Hlohi & Hwr & Hci).
pose proof (zsp_lo sp Hsp) as HL. unfold img_limit, SP_LO in *. pose proof stack_max_size_val as HS.
unfold region_ok. rewrite Hb. cbn [base_val]. rewrite !Z.add_0_l.
split; [lia|]. split; [lia|]. split.
- intros o Ho. pose proof (zallb_sound _ _ _ o Hw ltac:(lia)) as Ho'. unfold img_writable_ok in Ho'.
unfold writable_at. rewrite Z.add_0_l.
apply (wview_grows segs (fun _ => None)); [intros x Hx; exfalso; apply Hx; reflexivity|].
destruct (wview segs (fun _ => None) (Z_to_bv 64 o)); [discriminate| discriminate Ho'].
- apply Forall_forall. intros c Hin.
pose proof (proj1 (forallb_forall _ _) Hc c Hin) as Hck.
pose proof (chunk_inside_facts r c (proj1 (forallb_forall _ _) Hci c Hin)) as (C1 & C2 & C3).
intros i Hi. unfold img_chunk_ok in Hck.
assert (Hm : m0 (Z_to_bv 64 (0 + c_off c + i)) = None).
{ apply m0_below. cbn [c_off c_len] in Hi. lia. }
unfold mbyte. rewrite Hm. rewrite Z.add_0_l in *.
unfold c_len in Hi.
destruct (c_val c) as [w v|len|len|d s len] eqn:Hcv; try discriminate Hck; cbn [cbyte cv_len] in Hi |- *.
+ pose proof (zallb_sound _ _ _ (c_off c + i) Hck ltac:(lia)) as Hz. unfold img_zero_ok, img_byte in Hz.
destruct (seg_rom segs (Z_to_bv 64 (c_off c + i))) as [b|]; [|discriminate].
exists (Z_to_bv 8 0). split; [reflexivity|]. f_equal.
unfold bv_eqb in Hz. apply Z.eqb_eq in Hz. apply bv_eq. exact Hz.
+ pose proof (zallb_sound _ _ _ (c_off c + i) Hck ltac:(lia)) as Hz. unfold img_byte_ok, img_byte in Hz.
unfold img_byte.
destruct (seg_rom segs (Z_to_bv 64 (c_off c + i))) as [b|]; [|discriminate].
exists b. split; reflexivity.
Qed.
Lemma regs_ok_init : regs_ok E regs0 (regupd (regupd bvmap_empty 10 (Z_to_bv 64 0)) 2 sp).
Proof using .
intros r. unfold sr_get, regs0.
assert (Hsr : forall r' : reg, bv_unsigned r' <> 2 ->
sv_denot E (if bv_eqb r' 0 then SLit 0 else nth (ridx r') [SLit 0; SLit 0; SOff 0 0] (SLit 0))
= Z_to_bv 64 0).
{ intros r' Hr'. destruct (bv_eqb r' 0); [reflexivity|]. unfold ridx.
destruct (Z.to_nat (bv_unsigned r')) as [|[|[|k]]] eqn:Hk; try reflexivity; [exfalso; lia|].
destruct k; reflexivity. }
destruct (Z.eq_dec (bv_unsigned r) 2) as [Hr2|Hr2].
- assert (r = 2%bv) as -> by (apply bv_eq; exact Hr2).
rewrite getr_same by reg_neq_tac.
match goal with |- _ = sv_denot E ?v => replace v with (SOff 0 0) by reflexivity end.
symmetry. apply sv_denot_SOff0.
- rewrite Hsr by exact Hr2.
rewrite getr_other by (intros H; apply Hr2; rewrite H; reflexivity).
destruct (Z.eq_dec (bv_unsigned r) 10) as [Hr10|Hr10].
+ assert (r = 10%bv) as -> by (apply bv_eq; exact Hr10). rewrite getr_same by reg_neq_tac. reflexivity.
+ rewrite getr_other by (intros H; apply Hr10; rewrite H; reflexivity).
unfold getr. destruct (bv_eqb r 0); [reflexivity|].
unfold reg_get, bvmap_get, bvmap_empty. rewrite tget_empty. reflexivity.
Qed.
Lemma facts_ok_init : forall two : bool,
(if two then 2 <= length av else True)%nat -> facts_ok E (G0 two).
Proof using Hlau Hsp Hva Hve.
intros two Htwo. unfold facts_ok, G0; cbn [f_atoms f_conds f_alias atoms_ok conds_ok alias_ok].
split; [|split; exact I].
pose proof LF as L. pose proof (argc_bounds av Hva) as HA. pose proof (envc_bound ev Hve) as HE.
pose proof (zsp_al sp Hsp) as HAL. pose proof (z_strs_top av ev K) as HT.
pose proof (z_argv_end av ev K 0 ltac:(lia)) as HZ0.
pose proof (ew2 sp av ev K Hsp Hva HK xw xd) as E2.
pose proof (n_items_mod2 av ev) as HN.
unfold afact_ok, ptr_fact, str_fact; cbn [af_lo af_hi af_al2].
rewrite ew0, (ew1 sp av ev K Hsp HK), (ew3 sp av ev K Hva), (ew4 sp av ev K Hsp HK),
(ew5 sp av ev K Hsp HK), (ew6 sp av ev K Hsp HK).
change (2^4) with 16. change (2^3) with 8. change (2^0) with 1. rewrite !Z.mod_1_r.
assert (H8b : (zsp + 16 + 8 * Z.of_nat (length av)) mod 8 = 0).
{ replace (zsp + 16 + 8 * Z.of_nat (length av)) with (zsp + 8 * (2 + Z.of_nat (length av))) by lia.
apply mod8_of_mod16. exact HAL. }
assert (H8c : (zsp + 16 + 8 * Z.of_nat (length av) + 8 * Z.of_nat (length ev) + 8) mod 8 = 0).
{ replace (zsp + 16 + 8 * Z.of_nat (length av) + 8 * Z.of_nat (length ev) + 8)
with (zsp + 8 * (3 + Z.of_nat (length av) + Z.of_nat (length ev))) by lia.
apply mod8_of_mod16. exact HAL. }
assert (H8d : z_rand zsp K av ev mod 8 = 0).
{ unfold z_rand, z_auxv, z_envp, AUXV_N. destruct (ls_rseq K);
[ replace (zsp + 16 + 8 * Z.of_nat (length av) + 8 * Z.of_nat (length ev) + 8 + 464 + 8 * (n_items av ev mod 2))
with (zsp + 8 * (61 + Z.of_nat (length av) + Z.of_nat (length ev) + n_items av ev mod 2)) by lia
| replace (zsp + 16 + 8 * Z.of_nat (length av) + 8 * Z.of_nat (length ev) + 8 + 432 + 8 * (n_items av ev mod 2))
with (zsp + 8 * (57 + Z.of_nat (length av) + Z.of_nat (length ev) + n_items av ev mod 2)) by lia ];
apply mod8_of_mod16; exact HAL. }
unfold z_auxv, z_envp in *. unfold SP_LO, SP_HI in *.
destruct two; repeat split; try lia.
Qed.
Theorem init_st_ok : forall (two : bool) (img : smem),
(if two then 2 <= length av else True)%nat ->
img_check segs img = true ->
@st_ok segs fx0 E (ss0 (Z.of_N pc) ph W two rseq img) (init_machine_state segs pc ph sp mbase draw inp).
Proof using HW Hlau Hsp Hva Hve Hvl Hxd Hxh Hxr Hxg Hxla Hxf.
intros two img Htwo Himg. unfold img_check in Himg. apply andb_prop in Himg as [Hiok Hipw].
rewrite init_mkst. unfold st_ok, ss0, mkst;
cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem
ss_pc ss_regs ss_mem ss_resv ss_facts resv_denot].
split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [reflexivity|]. split; [reflexivity|]. split; [apply regs_ok_init|].
split; [|apply facts_ok_init; exact Htwo].
split; [|split].
- rewrite regions_wf_app, regions_wf_stack, (img_regions_wf segs) by exact Hiok. reflexivity.
- apply Forall_app. split.
+ unfold stack_regions.
constructor; [apply region_ok_free|].
constructor; [apply region_ok_hdr; exact Htwo|].
constructor; [apply region_ok_argvnull|].
constructor; [apply region_ok_envnull|].
constructor; [apply region_ok_auxv|].
constructor; [apply region_ok_auxvT|].
constructor; [apply region_ok_rand|].
constructor; [apply region_ok_argv0|].
destruct two; [|constructor]. constructor; [apply region_ok_argv1; exact Htwo| constructor].
+ apply Forall_forall. intros r Hin. apply region_ok_img.
exact (proj1 (forallb_forall _ _) Hiok r Hin).
- apply pairwise_disjoint_app.
+ apply pairwise_disjoint_stack. exact Htwo.
+ apply (img_pairwise_sound segs); assumption.
+ intros r1 r2 H1 H2. unfold extent_disjoint. right.
pose proof (stack_regions_lo two r1 H1).
pose proof (img_regions_hi segs img r2 Hiok H2) as [Hlo2 Hhi2].
rewrite (img_regions_base segs img r2 Hiok H2). cbn [base_val]. lia.
Qed.
Lemma afact_ok_argc : forall lo hi : Z,
lo <= Z.of_nat (length av) <= hi -> afact_ok E 3 (mkAF lo hi 0).
Proof using Hva.
intros lo hi H. unfold afact_ok; cbn [af_lo af_hi af_al2]. rewrite (ew3 sp av ev K Hva).
change (2^0) with 1. rewrite Z.mod_1_r. lia.
Qed.
Lemma sext32_argc : sv_denot E (SExt true 32 (SOff 3 0)) = sv_denot E (SOff 3 0).
Proof using Hva.
pose proof (ew3 sp av ev K Hva xw xd) as H3. pose proof (argc_bounds av Hva).
cbn [sv_denot]. rewrite Z.add_0_r, H3.
apply bv_eq. unfold sext. rewrite bv_sign_extend_unsigned.
unfold bv_signed. rewrite bv_extract_unsigned, Z.shiftr_0_r, !Z_to_bv_unsigned.
unfold bv_swrap, bv_wrap.
change (bv_modulus 64) with (2^64). change (bv_modulus 32) with (2^32).
change (bv_half_modulus 32) with (2^31).
rewrite (Z.mod_small (Z.of_nat (length av)) (2^64)) by lia.
rewrite (Z.mod_small (Z.of_nat (length av)) (2^32)) by lia.
rewrite (Z.mod_small (_ + 2^31) (2^32)) by lia.
rewrite ?Z.mod_small by lia. lia.
Qed.
End u.
Fixpoint cond_caps_whi (l : list acond) (n : nat) (whi lo hi : Z) : bool :=
match l with
| [] => false
| c :: l' =>
(match ac_c c, ac_a c, ac_b c with
| BC_GEU, SOff O 0, SOff m K =>
Nat.eqb m n && (whi <=? K) && (0 <=? lo + K) && (hi + K <? 2 ^ 64)
| _, _, _ => false
end) || cond_caps_whi l' n whi lo hi
end.
Definition wr_below_sp (G : facts) (rs : smem) : bool :=
match atom_lookup (f_atoms G) 0 with
| None => false
| Some f0 =>
forallb (fun r =>
(r_whi r <=? r_wlo r) ||
match r_base r with
| None => r_whi r <=? af_lo f0
| Some O => r_whi r <=? 0
| Some n => match atom_lookup (f_atoms G) n with
| Some f => (af_hi f + r_whi r <=? af_lo f0)
|| cond_caps_whi (f_conds G) n (r_whi r) (af_lo f) (af_hi f)
| None => false
end
end) rs
end.
Lemma acond_geu_sp_intro : forall E n K,
0 <= bv_unsigned (ew E n) + K <= bv_unsigned (ew E 0) ->
branch_taken BC_GEU (sv_denot E (SOff 0 0)) (sv_denot E (SOff n K)) = true.
Proof.
intros E n K HK. pose proof (u64_range (ew E 0)) as H0.
cbn [branch_taken sv_denot]. unfold bv_ltu. rewrite Z.add_0_r, !Z_to_bv_unsigned.
change (bv_wrap 64 ?x) with (x mod 2^64). rewrite !Z.mod_small by lia.
apply negb_true_iff. apply Z.ltb_ge. lia.
Qed.
Lemma cond_caps_whi_sound : forall E l n whi lo hi,
conds_ok E l -> cond_caps_whi l n whi lo hi = true ->
lo <= bv_unsigned (ew E n) <= hi ->
bv_unsigned (ew E n) + whi <= bv_unsigned (ew E 0).
Proof.
intros E l n whi lo hi. induction l as [|c l IH]; cbn [cond_caps_whi conds_ok]; intros Hok H Hn;
[discriminate|].
destruct Hok as [Hc Hl]. apply orb_prop in H as [H|H]; [|exact (IH Hl H Hn)]. clear IH Hl.
destruct c as [cc ca cb]; cbn [ac_c ac_a ac_b] in H. unfold acond_ok in Hc; cbn [ac_c ac_a ac_b] in Hc.
destruct cc; try discriminate H.
destruct ca as [|n0 z0| | | | | | | | |]; try discriminate H.
destruct n0; [|discriminate H]. destruct z0; try discriminate H.
destruct cb as [|m K| | | | | | | | |]; try discriminate H.
rewrite !andb_true_iff in H. destruct H as [[[Hm Hw] Hlo] Hhi].
apply Nat.eqb_eq in Hm. subst m. apply Z.leb_le in Hw. apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi.
pose proof (u64_range (ew E 0)) as H0.
cbn [branch_taken sv_denot] in Hc. unfold bv_ltu in Hc. rewrite Z.add_0_r, !Z_to_bv_unsigned in Hc.
change (bv_wrap 64 ?x) with (x mod 2^64) in Hc. rewrite !Z.mod_small in Hc by lia.
apply negb_true_iff in Hc. apply Z.ltb_ge in Hc. lia.
Qed.
Lemma wr_below_sp_sound : forall E G rs x,
facts_ok E G -> wr_below_sp G rs = true -> in_wrange E rs x -> x < bv_unsigned (ew E 0).
Proof.
intros E G rs x HG H (r & Hin & Hx). unfold wr_below_sp in H.
destruct (atom_lookup (f_atoms G) 0) as [f0|] eqn:H0; [|discriminate].
pose proof (atom_lookup_ok E _ _ _ (proj1 HG) H0) as (Hf0 & _).
pose proof (proj1 (forallb_forall _ _) H r Hin) as Hr. cbn beta in Hr.
apply orb_prop in Hr as [Hr|Hr]; [apply Z.leb_le in Hr; lia|].
destruct (r_base r) as [[|n]|] eqn:Hb; cbn [base_val] in Hx.
- apply Z.leb_le in Hr. lia.
- destruct (atom_lookup (f_atoms G) (S n)) as [f|] eqn:Hn; [|discriminate].
pose proof (atom_lookup_ok E _ _ _ (proj1 HG) Hn) as (Hf & _).
apply orb_prop in Hr as [Hr|Hr]; [apply Z.leb_le in Hr; lia|].
pose proof (cond_caps_whi_sound E (f_conds G) (S n) (r_whi r) (af_lo f) (af_hi f)
(proj1 (proj2 HG)) Hr Hf). lia.
- apply Z.leb_le in Hr. lia.
Qed.
Lemma bytes_at_frame_sp : forall E G rs m m' a bs,
facts_ok E G -> wr_below_sp G rs = true -> frame_of E rs m m' ->
bv_unsigned (ew E 0) <= a -> a + Z.of_nat (length bs) <= 2^64 ->
bytes_at m a bs -> bytes_at m' a bs.
Proof.
intros E G rs m m' a bs HG Hw Hfr Ha Hnw H.
pose proof (u64_range (ew E 0)).
apply (bytes_at_frame m m' a bs); [|lia|exact Hnw|exact H].
intros x Hx. apply Hfr. intros Hin. pose proof (wr_below_sp_sound E G rs _ HG Hw Hin). lia.
Qed.

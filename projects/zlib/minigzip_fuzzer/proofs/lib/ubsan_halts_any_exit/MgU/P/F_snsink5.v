(* gzio c3: the snprintf sink in submission 5's FILE layout.  While vfprintf runs printf_core on vsnprintf's
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (inv3) *)
   FILE, the FILE's buffer is vfprintf's 80-byte internal one, its write function sn_write and its lock -1;
   close and seek are 0 (vsnprintf zeroes the FILE), hence [file_cells_cs 0 0].  The sink's state is the text
   written so far; [OUT_sn] (F_printf_iface) promises nothing past 80 bytes, so only fwritex's fitting path
   runs (MgU.P.F_fwritex_gen.fwx_fit_cs).  The statements are submission 3's sink lemmas, over this layout. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import SFModel Arr ITree Nodes Decode SysStep Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad PrintfModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_lib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_fwritex.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_fwritex_gen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_printf_snsink.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].

Notation SN_WRITE := (symaddr Symbols.Ubsan.s_sn_write)%Z (only parsing).

Lemma rw_cells_recast5 : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma file_cells_cs_flags_byte : forall m A closefn seekfn flags wend wpos wbase writefn buf bufsize fd mode lbf tail,
  rw_cells usegs m A (file_cells_cs closefn seekfn flags wend wpos wbase writefn buf bufsize fd mode lbf tail) ->
  rw_cells usegs m A [CB 1 [Z_to_bv 8 (bv_unsigned flags)]].
Proof.
  intros until tail. intros FC. unfold file_cells_cs in FC.
  apply (proj1 (rw_cells_app usegs m A [_] _)) in FC. destruct FC as [F0 _].
  pose proof (rw_cells_recast5 m A _ [CB 1 [Z_to_bv 8 (bv_unsigned flags)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned flags) 8))] F0
                ltac:(cbn; repeat split) ltac:(reflexivity)) as F1.
  apply (proj1 (rw_cells_app usegs m A [_] _)) in F1. exact (proj1 F1).
Qed.

Lemma zb_length5 : forall l, length (zb l) = length l.
Proof. intros. unfold zb. apply length_map. Qed.
Lemma zb_app5 : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof. intros. unfold zb. apply map_app. Qed.

Lemma implM_get_l5 : forall {St B} (k : St -> M St B) s Q ms, implM usegs (k s) s Q ms -> implM usegs (mbind mget k) s Q ms.
Proof. intros. exact H. Qed.
Lemma implM_put5 : forall {St} (s s' : St) Q ms, evt usegs (Q tt s') ms -> implM usegs (mput s') s Q ms.
Proof. intros. unfold implM, mput. apply impl_ret_ok. exact H. Qed.

Lemma land32_mod_low : forall f, Z.land f 32 = Z.land (f mod 2^8) 32.
Proof.
  intros f. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.lt_ge_cases n 8).
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite (Z.bits_above_log2 32 n) by (cbn; lia). rewrite !andb_false_r. reflexivity.
Qed.

Section SnSink5.
  Variables (Fp B TOP : Z) (tail0 : list byte).

  (** the sink: vsnprintf's FILE at [Fp] writing into the internal buffer [B], the text so far [o] at its
      start; [tail0] (the FILE's last 80 bytes: the cookie, ...) never changes *)
  Definition SINK_snf (m : mem) (o : list Z) : Prop :=
    exists (flags mode : word) (rest : list byte),
      rw_cells usegs m Fp (file_cells_cs 0 0 flags (B + 80) (B + zlength o) B SN_WRITE B 80 0 mode 0xffffffff tail0)
      /\ Z.land (bv_unsigned flags) 32 = 0 /\ Z.land (bv_unsigned flags) 8 = 0
      /\ rw_cells usegs m B [CB 80 (zb o ++ rest)]
      /\ zlength o + zlength rest = 80
      /\ 0 < B /\ B + 80 < 2^63 /\ GLOBALS_TOP <= B
      /\ (B + 80 <= Fp \/ Fp + 232 <= B) /\ 0 <= Fp /\ Fp + 232 < 2^63
      /\ TOP <= Fp /\ TOP <= B.

  Lemma snf_sink_frame : sink_frame_stmt Fp B 80 SINK_snf.
  Proof.
    unfold sink_frame_stmt. intros W m m' o (flags & mode & rest & FC & FL32 & FL8 & BUF & LEN & RB) MU WM D1 D2.
    exists flags, mode, rest.
    split; [|split; [exact FL32 | split; [exact FL8 | split; [| split; [exact LEN | exact RB]]]]].
    - eapply rw_cells_transport; [exact FC | exact MU | exact WM |].
      eapply MgU.P.F_printf_snsink.Forall_disjoint_from; [exact D1 | lia | cbn [cells_size file_cells_cs csize Nat.add]; lia | cbn [cells_size file_cells_cs csize Nat.add]; lia].
    - eapply rw_cells_transport; [exact BUF | exact MU | exact WM |].
      eapply MgU.P.F_printf_snsink.Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia].
  Qed.

  Lemma snf_sink_flags : sink_flags_stmt Fp SINK_snf.
  Proof.
    unfold sink_flags_stmt. intros m o (flags & mode & rest & FC & FL32 & _).
    exists (Z_to_bv 8 (bv_unsigned flags)). split; [eapply file_cells_cs_flags_byte; exact FC|].
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 (bv_unsigned flags)) with ((bv_unsigned flags) mod 2^8).
    rewrite <- land32_mod_low. exact FL32.
  Qed.

  Lemma snf_topok : topok_stmt (TOPOK_sn TOP).
  Proof. unfold topok_stmt, TOPOK_sn. intros. lia. Qed.

  Lemma snf_out : out_stmt Fp B 80 SINK_snf (TOPOK_sn TOP) OUT_sn.
  Proof.
    unfold out_stmt. intros until canary. intros HS SRC RNG LB Ha1 Ha2 ST LO GLO SPHI TQ SSP MI D1 D2 D3 D4 D5. rename st into o.
    destruct HS as (flags & mode & rest & FC & FL32 & FL8 & BUF & LEN & B0 & BHI & BG & SEPFB & F0 & FHI & T1 & T2).
    unfold TOPOK_sn in TQ. unfold OUT_DEPTH, GLOBALS_TOP in *.
    pose proof (zb_length5 o) as LZo. pose proof (zb_length5 bs) as LZb.
    pose proof (bytes_at_bound _ _ _ _ SRC) as SB. rewrite LZb in SB.
    pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0. change (2 ^ Z.of_N 64) with (2^64) in RA0.
    set (S := bv_unsigned a0) in *.
    (* mget, then the fit test *)
    unfold OUT_sn. apply implM_get_l5.
    destruct (Z.leb_spec0 (zlength o + zlength bs) SN_CAP) as [FIT|NOFIT]; [| apply implM_unr].
    cbv iota. apply implM_put5.
    unfold SN_CAP in FIT. unfold zlength in *.
    (* the buffer as the text so far, then the free room *)
    apply (rw_cells_recast5 m B _ [CB (length (zb o)) (zb o); CB (length rest) rest]) in BUF;
      [| cbn; repeat split | cbn [cells_bytes cbytes]; rewrite !app_nil_r; reflexivity].
    apply (proj1 (rw_cells_app usegs m B [_] _)) in BUF. destruct BUF as [BUFo BUFr].
    cbn [cells_size csize Nat.add] in BUFr. rewrite Nat.add_0_r, LZo in BUFr.
    destruct (stk_split _ _ _ (bv_unsigned sp - 64) _ ST ltac:(lia)) as [ST1 ST2].
    eapply evt_mono.
    { eapply (MgU.P.F_fwritex_gen.fwx_fit_cs ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                Fp 0 0 flags (B + 80) (B + Z.of_nat (length o)) B SN_WRITE B 80 0 mode 0xffffffff tail0
                (length rest) rest (zb bs) S (Z.of_nat (length bs)) (bv_unsigned sp - 64)).
      - exact FC.
      - exact BUFr.
      - lia.
      - exact SRC.
      - rewrite LZb. reflexivity.
      - unfold S. rewrite Z_to_bv_bv_unsigned. reflexivity.
      - exact Ha1.
      - exact Ha2.
      - lia. - lia. - lia. - lia. - lia.
      - exact ST2. - lia. - lia. - lia.
      - exact MI.
      - lia. - lia. - lia. - lia. - lia. - lia. - lia. }
    cbv beta. intros ms' P. unfold MgU.P.F_fwritex_gen.fwx_ret_post_cs in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MU & WM & MI' & ST' & FC' & DST' & SRC').
    rewrite zb_length5 in DST'.
    unfold out_post, SR. eexists x5, x6, x7, _, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, m'.
    split; [reflexivity|].
    split. { eapply munch_weaken; [|exact MU]. unfold sub_fp; cbn [outside]; intros; lia_nd. }
    split; [exact WM|]. split; [exact MI'|].
    split. { eapply stk_merge; [ eapply stk_transport_disjoint; [exact ST1 | exact MU | exact WM | cbn [disjoint_from]; lia] | exact ST' | lia ]. }
    split.
    { exists flags, mode, (skipn (length bs) rest).
      assert (BUFo' : rw_cells usegs m' B [CB (length (zb o)) (zb o)]).
      { eapply rw_cells_transport; [exact BUFo | exact MU | exact WM |]. cbn [disjoint_from cells_size csize Nat.add]. rewrite LZo. lia. }
      split.
      { replace (B + zlength (o ++ bs)) with (B + Z.of_nat (length o) + Z.of_nat (length bs))
          by (unfold zlength; rewrite length_app; lia).
        exact FC'. }
      split; [exact FL32|]. split; [exact FL8|].
      split.
      { assert (BALL : rw_cells usegs m' B ([CB (length (zb o)) (zb o)] ++ [CB (length bs) (zb bs); CB (length rest - length bs) (skipn (length bs) rest)])).
        { apply (proj2 (rw_cells_app usegs _ _ _ _)). split; [exact BUFo'|].
          cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, LZo. exact DST'. }
        eapply rw_cells_recast5; [exact BALL | |].
        - cbn. split; [|exact I]. rewrite length_app, zb_length5, length_app, length_skipn. unfold SN_CAP in *. lia.
        - cbn [app cells_bytes cbytes]. rewrite !app_nil_r, zb_app5, <- app_assoc. reflexivity. }
      split. { unfold zlength. rewrite length_app, length_skipn. lia. }
      unfold GLOBALS_TOP. repeat split; lia. }
    split.
    { destruct SSP as [S1 S2]. unfold ssp_cells, got_ssp, ssp_guard in *. split.
      - eapply rw_cells_transport; [exact S1 | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia].
      - eapply rw_cells_transport; [exact S2 | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia]. }
    exact SRC'.
  Qed.
End SnSink5.

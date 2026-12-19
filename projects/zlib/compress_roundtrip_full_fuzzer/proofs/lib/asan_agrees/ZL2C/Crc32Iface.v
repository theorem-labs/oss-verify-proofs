(*              crc32 port (                       ) of live GzW/Crc32Iface.v md5                                  onto rt292 *)
(** * GzW.Crc32Iface: crc32(crc, buf, len) on gzio_fuzzer's image, in submission 5's machine framework
(* reloc_lits: moved to the unpatched link (inv3) *)

    [crc32_stmt] has the shape of submission 5's [P.Zg_adler32_iface.adler32_stmt] (the contract read_buf's
    adler32 call uses), for crc32 at         with the model's [crc32_upd].  [crc32_call] proves it from
    submission 1's proof moved to gzio's link ([GzW.S1.S0Fuzz_crc.s0_crc32], at any FP state):
    - submission 1 runs the same machine ([RiscvSemantics.step]) from [mkst regs pc m rom], and its result keeps
      the callee-saved registers and changes memory only in the 80-byte frame below sp ([frame_mod]);
    - [GzW.RegsFull] gives the [mkR] shape of the final register file;
    - its model, the braided [crc32_z_model], is the bytewise CRC ([CkMathCrc.crc32_z_model_spec]), which is
      submission 5's [crc32_upd] ([crc32_spec_upd] below). *)

(* L1a (            ,           ,           s2): the two-world form. The original plain image is named only as SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M and by position (ImgOS.ReproOSegs), so this file builds at mat-gz1 and at the patched materials alike *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Crc Require Entry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2C Require RtROSegs.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_agrees.World.SrcO_zlib_compress_roundtrip_full_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr Exec MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.GzW.RegsFull.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2C Require Import Crc32Null.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.GzW.S1.PropExec ubsan_agrees.GzW.S1.CatSim ubsan_agrees.GzW.S1.Hoare ubsan_agrees.GzW.S1.SeqExec ubsan_agrees.GzW.S1.RefMemcpyLib ubsan_agrees.GzW.S1.Frame ubsan_agrees.GzW.S1.StoreOk ubsan_agrees.GzW.S1.FuzzMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2C.S1 Require S0FuzzBase S0FuzzIface S0Fuzz_crc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.GzW.S1.cks.CkXt ubsan_agrees.GzW.S1.cks.CkModel ubsan_agrees.GzW.S1.cks.CkMathCrc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module S1P := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.PropExec.
(* kitfix4 alias stage: Module S1C := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.CatSim expanded *)
Module S1H := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.Hoare.
Module S1S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.SeqExec.
(* kitfix4 alias stage: Module S1R := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.RefMemcpyLib expanded *)
(* kitfix4 alias stage: Module S1F := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.Frame expanded *)
(* kitfix4 alias stage: Module S1O := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.StoreOk expanded *)
(* kitfix4 alias stage: Module S1M := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.FuzzMem expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Module S1B := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2C.S1.S0FuzzBase.
(* kitfix4 alias stage: Module S1I := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2C.S1.S0FuzzIface expanded *)
(* kitfix4 alias stage: Module S1Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2C.S1.S0Fuzz_crc expanded *)
(* kitfix4 alias stage: Module CX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.cks.CkXt expanded *)
(* kitfix4 alias stage: Module CM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.S1.cks.CkModel expanded *)
Module CC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkMathCrc.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The model: submission 1's bytewise CRC is submission 5's crc32_upd         *)
(* ------------------------------------------------------------------------- *)

Lemma xtn_same : forall n c, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkXt.xtn n c = ZChecksum.xtn n c.
Proof. induction n as [|n IH]; intros c; [reflexivity|]. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkXt.xtn ZChecksum.xtn]. rewrite IH. reflexivity. Qed.

Lemma crc_fold_same : forall bs c, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkXt.crc_fold c bs = ZChecksum.crc_fold c bs.
Proof.
  induction bs as [|b bs IH]; intros c; [reflexivity|].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkXt.crc_fold, ZChecksum.crc_fold in *. cbn [fold_left]. rewrite IH. f_equal.
Qed.

Lemma crc_pre_same : forall c, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkModel.crc_pre c = Z.lxor (wrap32 c) MASK32.
Proof.
  intros c. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkModel.crc_pre, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkModel.M32, wrap32, MASK32. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.lnot_spec, Z.lxor_spec, Z.land_spec by lia.
  destruct (Z.testbit 4294967295 n), (Z.testbit c n); reflexivity.
Qed.

Lemma crc32_spec_upd : forall c bs, CC.crc32_spec c bs = crc32_upd c bs.
Proof.
  intros c bs. unfold CC.crc32_spec, crc32_upd, crc32_model.
  rewrite crc_pre_same, crc_fold_same. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The contract                                                              *)
(* ------------------------------------------------------------------------- *)

Definition crc32_postS (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp).

(** crc32(crc, buf, len): the buffer [d] below the stack's low bound, an 80-byte frame below sp, the return
    address even (a jal's) *)
Definition crc32_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (crc B lo : Z) (d : list byte),
    0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
    bytes_at psegs m B d -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
    B + Z.of_nat (length d) <= lo -> bv_unsigned ra mod 2 = 0 ->
    evt psegs (crc32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                 (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz (Z.of_nat (length d))) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_CRC32) fc None m (seg_rom psegs)).

(* ------------------------------------------------------------------------- *)
(* Submission 1's premises and conclusions, in submission 5's terms           *)
(* ------------------------------------------------------------------------- *)

Lemma msteps_s1 : forall a b, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.CatSim.msteps psegs a b -> msteps psegs a b.
Proof.
  intros a b H. induction H as [ms|ms ms1 ms2 Hsvc Hst _ IH]; [apply msteps_refl|].
  eapply msteps_cons; [split; [exact Hsvc| exact Hst]| exact IH].
Qed.

(** gzio's first segment (       ..       , read only) holds crc_table and crc_braid_table *)
Lemma ro_tables : forall i, 0x10688 <= i < 0x11a88 -> ro_addr psegs (wz i) = true.
Proof.
  intros i Hi. unfold ro_addr. rewrite unsigned_lit by lia.
  unfold psegs. rewrite RtROSegs.rtsegs_rec. cbn [find_segment seg_base seg_size Z.of_N].
  replace ((65536 <=? i) && (i + 1 <=? 65536 + 20480))%bool with true
    by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma img_ok_of_inv : forall m, mem_inv psegs m -> S1B.img_ok m.
Proof.
  intros m MI i Hi. unfold S1B.RO_LO, S1B.RO_HI in Hi.
  destruct (m (wz i)) as [b|] eqn:E; [|reflexivity]. exfalso.
  pose proof (mem_inv_ro psegs m (wz i) b MI E) as R. rewrite ro_tables in R by lia. discriminate R.
Qed.

Lemma rdn1_mrd : forall m a b, mrd psegs m a = Some b -> S1P.rdn psegs m a 1 = Some [b].
Proof.
  intros m a b H. unfold mrd in H. cbn [S1P.rdn].
  destruct (m a) as [b0|] eqn:E.
  - injection H as <-. reflexivity.
  - (* the two frameworks' seg_rom are the same definition *)
    replace (S1P.seg_rom psegs a) with (seg_rom psegs a) by reflexivity. rewrite H. reflexivity.
Qed.

Lemma bytes_at_s1 : forall d m B, bytes_at psegs m B d ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.FuzzMem.bytes_at psegs m B (length d) = map (fun b : byte => bv_unsigned b) d.
Proof.
  induction d as [|b d IH]; intros m B (H0 & H1 & H); [reflexivity|].
  cbn [length OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.FuzzMem.bytes_at map]. f_equal.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.FuzzMem.byte_at. rewrite (rdn1_mrd m _ b); [reflexivity|].
    specialize (H 0%nat ltac:(cbn; lia)). cbn [nth_error] in H. rewrite <- H. unfold wa. f_equal. f_equal. lia.
  - apply IH. cbn [length] in H1. split; [lia|]. split; [lia|].
    intros i Hi. specialize (H (S i) ltac:(cbn [length]; lia)). cbn [nth_error] in H. rewrite <- H. unfold wa. f_equal. f_equal. lia.
Qed.

Lemma bytes_map : forall d : list byte, CC.bytes (map (fun b : byte => bv_unsigned b) d).
Proof.
  intros d. unfold CC.bytes. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma store_ok_of_stk : forall m lo usp, stk psegs m lo usp -> lo <= usp - 80 ->
  store_ok psegs m (wz (usp - 80)) 80 = true.
Proof.
  intros m lo usp (Hlo & Hhi & H) LO.
  replace (wz (usp - 80)) with (wa (usp - 80 + 0)) by (unfold wa; f_equal; lia).
  apply (wr_at_store_ok psegs m (usp - 80) 80 0 80); [| lia| lia].
  split; [lia|]. split; [lia|]. intros i Hi. apply (H (usp - 80 + i)). lia.
Qed.

(** what an 80-byte frame below sp, and nothing else, being written does to submission 5's memory facts *)
Lemma frame_post : forall m m' lo usp,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.Frame.frame_mod m m' [(wz (usp - 80), 80)] -> stk psegs m lo usp -> lo <= usp - 80 -> mem_inv psegs m ->
  munch [(lo, usp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo usp.
Proof.
  intros m m' lo usp [OUT GROW] STK LO MI.
  pose proof STK as (Hlo & Hhi & HS).
  assert (EU : bv_unsigned (wz (usp - 80)) = usp - 80) by (apply unsigned_lit; lia).
  assert (OUTZ : forall x : word, ~ (usp - 80 <= bv_unsigned x < usp) -> m' x = m x).
  { intros x Hx. apply OUT. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.Frame.outside]. split; [|exact I]. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.Frame.in_rng. rewrite EU. lia. }
  assert (WM : wmono psegs m m') by (intros x Hx; exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.StoreOk.wview_grows psegs m m' x GROW Hx)).
  split; [| split; [exact WM| split]].
  - intros x Hx. cbn [outside] in Hx. apply OUTZ. lia.
  - intros a. destruct (Z_lt_le_dec (bv_unsigned a) (usp - 80)) as [La|La];
      [unfold mem_ok_at; rewrite (OUTZ a ltac:(lia)); exact (MI a)|].
    destruct (Z_lt_le_dec (bv_unsigned a) usp) as [Ha|Ha];
      [|unfold mem_ok_at; rewrite (OUTZ a ltac:(lia)); exact (MI a)].
    pose proof (MI a) as Ma. unfold mem_ok_at in *.
    destruct (HS (bv_unsigned a) ltac:(lia)) as (Wv & b & Rb).
    assert (Ea : wa (bv_unsigned a) = a) by (unfold wa; apply Z_to_bv_bv_unsigned). rewrite Ea in Wv, Rb.
    apply andb_prop in Ma as [Ma1 Ma2]. rewrite Ma1. cbn [andb].
    destruct (m' a) as [b'|]; [|reflexivity].
    destruct (m a) as [b0|] eqn:Em.
    + exact Ma2.
    + unfold wview in Wv. rewrite Em in Wv. unfold ro_addr, seg_addr in *.
      destruct (find_segment psegs (bv_unsigned a) 1) as [sg|]; [|exfalso; apply Wv; reflexivity].
      destruct (seg_writable sg); [|exfalso; apply Wv; reflexivity]. cbn [negb andb] in *. exact Ma1.
  - split; [lia|]. split; [lia|]. intros a Ha. destruct (HS a Ha) as (Wv & b & Rb). split; [apply WM, Wv|].
    unfold mrd in *. destruct (m' (wa a)) as [b'|] eqn:E'; [exists b'; reflexivity|].
    destruct (m (wa a)) as [b0|] eqn:E.
    + exfalso. apply (GROW (wa a)); [rewrite E; discriminate| exact E'].
    + exists b. exact Rb.
Qed.

Local Lemma crc32_native : crc32_stmt.
Proof.
  intros until d. intros HC HB HBL HL BY MI STK LOSP SP63 BLO RAE.
  pose proof STK as (Hlo0 & Hhi & _).
  remember (bv_unsigned sp) as usp eqn:Eusp.
  remember (Z.of_nat (length d)) as len eqn:Elen.
  assert (Esp : sp = wz usp) by (subst usp; symmetry; apply Z_to_bv_bv_unsigned).
  set (R0 := mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6).
  assert (P1 : S1P.getr R0 1 = ra) by reflexivity.
  assert (P2 : S1H.ret_ok ra).
  { unfold S1H.ret_ok, S1S.v_jalr, S1P.jalr_tgtZ. rewrite Z.add_0_r, (S1H.land_m2_even _ RAE).
    apply Z_to_bv_bv_unsigned. }
  assert (P3 : S1P.getr R0 2 = wz usp) by exact Esp.
  assert (P4 : S1P.getr R0 10 = wz crc) by reflexivity.
  assert (P5 : S1P.getr R0 11 = wz B) by reflexivity.
  assert (P6 : S1P.getr R0 12 = wz len) by reflexivity.
  assert (P7 : len mod 2 ^ 32 = len) by (apply Z.mod_small; lia).
  assert (P8 : S1B.img_ok m) by (apply img_ok_of_inv; exact MI).
  assert (P9 : forall i, 0 <= i < len -> exists b : byte, S1P.rdn psegs m (wz (B + i)) 1 = Some [b]).
  { intros i Hi. destruct BY as (_ & _ & BYi). specialize (BYi (Z.to_nat i) ltac:(lia)).
    destruct (nth_error d (Z.to_nat i)) as [b|] eqn:Eb; [| apply nth_error_None in Eb; lia].
    exists b. apply rdn1_mrd. rewrite <- BYi. unfold wa. f_equal. f_equal. lia. }
  destruct (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2C.S1.S0Fuzz_crc.s0_crc32 (S1P.mkFP F fc) R0 m (seg_rom psegs) ra usp crc B len len P1 P2 P3 P4 P5 P6
              ltac:(lia) P7 HC ltac:(lia) ltac:(lia) ltac:(lia) (store_ok_of_stk m lo usp STK LOSP)
              ltac:(lia) P8 P9)
    as (r & m' & RUN & R10 & KCS & FM).
  assert (RUN' : msteps psegs (MS R0 F (wz Z_CRC32) fc None m (seg_rom psegs)) (MS r F ra fc None m' (seg_rom psegs))).
  { (* submission 1 states the entry as a bv literal *)
    assert (EPC : wz Z_CRC32 = (0x1ba00%bv : word)) by (apply bv_eq; reflexivity).
    rewrite EPC. exact (msteps_s1 _ _ RUN). }
  assert (FULL : rfull r) by (apply (msteps_rfull psegs _ _ RUN'); apply rfull_mkR).
  destruct (frame_post m m' lo usp FM STK LOSP MI) as (MU & WM & MI' & STK').
  exists (MS r F ra fc None m' (seg_rom psegs)). split; [exact RUN'|].
  unfold crc32_postS. rewrite <- Eusp.
  exists (reg_get r 5), (reg_get r 6), (reg_get r 7), (reg_get r 11), (reg_get r 12), (reg_get r 13), (reg_get r 14),
    (reg_get r 15), (reg_get r 16), (reg_get r 17), (reg_get r 28), (reg_get r 29), (reg_get r 30), (reg_get r 31), m'.
  split; [| split; [exact MU| split; [exact WM| split; [exact MI'| exact STK']]]].
  assert (K1 : reg_get r 1 = ra) by exact (KCS 1%bv ltac:(cbn; tauto)).
  assert (K2 : reg_get r 2 = sp) by exact (KCS 2%bv ltac:(cbn; tauto)).
  assert (K3 : reg_get r 3 = gp) by exact (KCS 3%bv ltac:(cbn; tauto)).
  assert (K4 : reg_get r 4 = tp) by exact (KCS 4%bv ltac:(cbn; tauto)).
  assert (K8 : reg_get r 8 = s0) by exact (KCS 8%bv ltac:(cbn; tauto)).
  assert (K9 : reg_get r 9 = s1) by exact (KCS 9%bv ltac:(cbn; tauto)).
  assert (K18 : reg_get r 18 = s2) by exact (KCS 18%bv ltac:(cbn; tauto)).
  assert (K19 : reg_get r 19 = s3) by exact (KCS 19%bv ltac:(cbn; tauto)).
  assert (K20 : reg_get r 20 = s4) by exact (KCS 20%bv ltac:(cbn; tauto)).
  assert (K21 : reg_get r 21 = s5) by exact (KCS 21%bv ltac:(cbn; tauto)).
  assert (K22 : reg_get r 22 = s6) by exact (KCS 22%bv ltac:(cbn; tauto)).
  assert (K23 : reg_get r 23 = s7) by exact (KCS 23%bv ltac:(cbn; tauto)).
  assert (K24 : reg_get r 24 = s8) by exact (KCS 24%bv ltac:(cbn; tauto)).
  assert (K25 : reg_get r 25 = s9) by exact (KCS 25%bv ltac:(cbn; tauto)).
  assert (K26 : reg_get r 26 = s10) by exact (KCS 26%bv ltac:(cbn; tauto)).
  assert (K27 : reg_get r 27 = s11) by exact (KCS 27%bv ltac:(cbn; tauto)).
  assert (K10 : reg_get r 10 = wz (crc32_upd crc (map (fun b : byte => bv_unsigned b) d))).
  { change (reg_get r 10) with (S1P.getr r 10). rewrite R10. f_equal.
    change SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments with psegs.
    rewrite Elen, Nat2Z.id, (bytes_at_s1 d m B BY), CC.crc32_z_model_spec by apply bytes_map.
    apply crc32_spec_upd. }
  rewrite (rfull_eta r FULL) at 1.
  rewrite K1, K2, K3, K4, K8, K9, K10, K18, K19, K20, K21, K22, K23, K24, K25, K26, K27.
  assert (RP : ret_pc ra = ra).
  { rewrite <- (Z_to_bv_bv_unsigned ra). apply ret_pc_even; [| exact RAE].
    pose proof (bv_unsigned_in_range 64 ra) as Hr. unfold bv_modulus in Hr. cbn in Hr. lia. }
  rewrite RP. reflexivity.
Qed.

Definition crc32_abi : Crc.Entry.abi :=
  ltac:(Crc.Entry.source_layout psegs Z_CRC32 msteps stk bytes_at mem_inv crc32_postS).

Theorem crc32_verified : Crc.Entry.framed crc32_abi.
Proof. Crc.Entry.source_proof crc32_native (eq_refl crc32_upd). Qed.

Theorem crc32_call : crc32_stmt.
Proof. Crc.Entry.source_link crc32_abi crc32_verified (eq_refl crc32_upd). Qed.

(** [crc32_call] with the model arguments first (the order submission 5's call sites give, as its
    [P.Zg_sto_rdo.adler32_call]) *)
Lemma crc32_callZ : forall (crc B lo : Z) (d : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
    bytes_at psegs m B d -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
    B + Z.of_nat (length d) <= lo -> bv_unsigned ra mod 2 = 0 ->
    evt psegs (crc32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                 (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz (Z.of_nat (length d))) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_CRC32) fc None m (seg_rom psegs)).
Proof. intros. eapply crc32_call; eassumption. Qed.

(** the byte values of a list of [Z] bytes, through [Z_to_bv 8] (submission 5's [zb8]) *)
Lemma map_unsigned_bytes : forall l : list Z, Forall (fun b => 0 <= b < 256) l ->
  map (fun b : byte => bv_unsigned b) (map (Z_to_bv 8) l) = l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|]. inversion H as [|? ? Hx Hl]; subst.
  cbn [map]. rewrite IH by exact Hl. f_equal. rewrite Z_to_bv_unsigned. apply bv_wrap_small.
  unfold bv_modulus. cbn. lia.
Qed.

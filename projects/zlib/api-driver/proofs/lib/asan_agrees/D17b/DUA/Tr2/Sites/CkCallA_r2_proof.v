(*                      (claim                                ;           's route (A)        /       ;           ): the PROOF
   of the site                                 (          revision 3, md5         ). Tree path
   D17b/DUA/Tr2/Sites/CkCallA_r2_proof.v.
   Route (A), the     b pattern of the plain twin (                         ): the twelve call parts follow from the 11-15
   ASan checksum CONTRACTS,         D17b/AU21e/CkA/CkAIface (crc32_z_stmtA .. adler32_combine_stmtA, ported unchanged to
   D17b/DUA/Tr2/AU21e/CkA/CkAIface), held as ONE Section hypothesis CKA0. The CkA function-proof cone (CrcA_* / AdlA_*,
   FREE in             ) discharges them later.
   Bridges from the site's premises to the contracts' (the local ckb_ lemmas):
   - HIGHMEM_LO <= lo -> KHIGH <= lo (the same number;    );
   - shbase_ok psegs m = rt_got m /\ rt_shbase m (the same cells: A_SHGOT = a___asan_memcpy_2, A_SHVAR, SHB);
   - ck_tabsA m -> ck_sh m (the tables are 8-aligned: shz0 over 1024 / 4096 / 128 bytes = 128 / 512 / 16 shadow bytes);
   - bytes_at + ck_shA -> ck_buf (zb (map bv_unsigned bs) = bs; shz -> unpoisoned per granule, as D6A/AsanMemset6a's
     am_unpoisoned_of_shz but with no 2^60 bound (ShadowA.shz_read's HT is not used by its proof, so ckb_shz_read
     restates it without); the buffer's shadow range = shrng; rng RNG adr len at every len (rev 3));
   - ck_rngA -> rng_aimg /\ rng_aimg_sh /\ rng RNG lo (usp - lo);
   - Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> ret_pc ra = ra (as D6A/AsanMemset6a's am_ret_pc_of_ret_ok);
   - asegs (AsanW/AImg) and psegs (DAImg) are the same term (Tgt_checksum_fuzzer_dsl_asan.M.loaded_segments).
   Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Step Frame Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AU21e.CkA Require Import CkAImg CkATables CkAShadow CkAIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require Import CkCallA_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** the HighMem floor is the 11-15 floor *)
Lemma ckb_khigh : forall lo, HIGHMEM_LO <= lo -> KHIGH <= lo.
Proof. intros lo H. unfold HIGHMEM_LO in H. unfold KHIGH. lia. Qed.

(** a jalr target is a fixed point of ret_pc (the proof of D6A/AsanMemset6a.am_ret_pc_of_ret_ok) *)
Lemma ckb_ret : forall ra : word, Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> ret_pc ra = ra.
Proof.
  intros ra H. unfold jalr_tgtZ in H. rewrite Z.add_0_r in H.
  pose proof (bv_unsigned_in_range 64 ra) as B. change (bv_modulus 64) with (2 ^ 64) in B.
  assert (L : Z.land (bv_unsigned ra) (-2) = bv_unsigned ra).
  { apply (f_equal bv_unsigned) in H. rewrite Z_to_bv_unsigned in H.
    assert (R0 : 0 <= Z.land (bv_unsigned ra) (-2)) by (apply Z.land_nonneg; lia).
    assert (R : Z.land (bv_unsigned ra) (-2) < 2 ^ 64).
    { apply Z_bounded_by_bits; [lia | exact R0 |].
      intros k Hk. rewrite Z.land_spec, (Z_testbit_high 64 (bv_unsigned ra) k) by lia. reflexivity. }
    rewrite bv_wrap_small in H; [exact H|]. unfold bv_modulus. lia. }
  assert (E : Z.testbit (bv_unsigned ra) 0 = false).
  { rewrite <- L, Z.land_spec. change (Z.testbit (-2) 0) with false. apply Bool.andb_false_r. }
  assert (M : bv_unsigned ra mod 2 = 0).
  { pose proof (Z.bit0_mod (bv_unsigned ra)) as T. rewrite E in T. cbn [Z.b2z] in T. lia. }
  rewrite <- (Z_to_bv_bv_unsigned ra). apply ret_pc_even; [exact B | exact M].
Qed.

(** ShadowA.shz_read without its unused bound P + len <= 2^60 (same proof) *)
Lemma ckb_shz_read : forall m P len x,
  0 <= P -> 0 < len -> shz psegs m P len -> P <= x < P + len ->
  exists k, mrd psegs m (wa (shadow_of x)) = Some (Z_to_bv 8 k) /\ addr_ok x k.
Proof.
  intros m P len x HP Hl [r [Hr Hu]] Hx.
  destruct Hu as (_ & _ & Hu).
  pose proof (nshz_pos P len HP Hl) as Hn.
  set (i := Z.shiftr x 3 - Z.shiftr P 3).
  assert (Hi0 : 0 <= i) by (subst i; pose proof (shr3_mono P x HP ltac:(lia)); lia).
  assert (HiN : Z.shiftr x 3 <= Z.shiftr (P + len - 1) 3) by (apply shr3_mono; lia).
  assert (Hil : (Z.to_nat i < length (shz_bytes P len r))%nat).
  { unfold shz_bytes. rewrite length_app, repeat_length. simpl. unfold nshz in *. subst i. lia. }
  specialize (Hu (Z.to_nat i) Hil).
  replace (shadow_of P + Z.of_nat (Z.to_nat i)) with (shadow_of x) in Hu
    by (unfold shadow_of; subst i; rewrite Z2Nat.id by lia; lia).
  unfold shz_bytes in Hu.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (Nat.pred (nshz P len))) as [Hlt|Hge].
  - rewrite nth_error_app1 in Hu by (rewrite repeat_length; exact Hlt).
    rewrite nth_error_repeat in Hu by exact Hlt.
    exists 0. split; [exact Hu|left; reflexivity].
  - rewrite nth_error_app2 in Hu by (rewrite repeat_length; exact Hge).
    rewrite repeat_length in Hu.
    assert (E : (Z.to_nat i - Nat.pred (nshz P len) = 0)%nat).
    { unfold nshz in *. subst i. lia. }
    rewrite E in Hu. simpl in Hu.
    exists r. split; [exact Hu|].
    destruct Hr as [->|(R1 & R2)]; [left; reflexivity|right; split; [exact R1|]].
    assert (Hg : Z.shiftr x 3 = Z.shiftr (P + len - 1) 3) by (unfold nshz in *; subst i; lia).
    rewrite !Z.shiftr_div_pow2 in Hg by lia. change (2 ^ 3) with 8 in Hg.
    Z.div_mod_to_equations. lia.
Qed.

(** ShadowA's shz is LibA/Shadow's per-granule unpoisoned (the proof of D6A/AsanMemset6a.am_unpoisoned_of_shz) *)
Lemma ckb_unpoisoned : forall m P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 64 ->
  shz psegs m P len -> unpoisoned m P (P + len).
Proof.
  intros m P len HP Hl HT H. split; [lia|]. split; [lia|]. intros G _ G1 G2.
  set (x := Z.min (8 * G + 7) (P + len - 1)).
  assert (Hx : P <= x < P + len) by (subst x; lia).
  assert (Gx : 8 * G <= x <= 8 * G + 7) by (subst x; lia).
  destruct (ckb_shz_read m P len x HP Hl H Hx) as (k & Hrd & Hok).
  assert (SX : shadow_of x = ASHOFF + G).
  { unfold shadow_of, SHB, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (x / 8 = G) by (symmetry; apply Z.div_unique with (r := x - 8 * G); lia). lia. }
  rewrite SX in Hrd. change psegs with asegs in Hrd.
  rewrite (mrd_no_image asegs m (ASHOFF + G) (ASHOFF + G + 1) (ASHOFF + G)) in Hrd
    by (try (apply no_image_asan); unfold ASHOFF; lia).
  exists (Z_to_bv 8 k). split; [exact Hrd|].
  unfold addr_ok in Hok. unfold gran_ok. rewrite sval_lit by lia.
  destruct Hok as [-> | (K1 & K2)]; [left; reflexivity | right].
  assert (XM : x mod 8 = x - 8 * G) by (symmetry; apply Z.mod_unique with (q := G); lia).
  subst x. split; [|lia]. lia.
Qed.

(** the bytes of a byte list, through Z and back *)
Lemma ckb_zb : forall bs : list byte, zb (map bv_unsigned bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. unfold zb in *. cbn [map]. f_equal; [|exact IH].
  apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

(** the site's buffer facts give the 11-15 ck_buf *)
Lemma ckb_buf : forall (RNG : footprint) (m : word -> option byte) (adr len : Z) (bs : list byte),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2 ^ 64 ->
  ck_shA RNG m adr len -> ck_buf RNG m adr (map bv_unsigned bs).
Proof.
  intros RNG m adr len bs B L A1 A2 [R SH].
  unfold ck_buf. rewrite length_map, L, ckb_zb.
  split; [exact B|]. split.
  { apply Forall_forall. intros z Hz. apply in_map_iff in Hz as (b & <- & _).
    pose proof (bv_unsigned_in_range 8 b) as Rb. change (bv_modulus 8) with 256 in Rb. lia. }
  split.
  { destruct (Z.eq_dec len 0) as [E|E].
    - rewrite E, Z.add_0_r. split; [lia|]. split; [lia|]. intros G H0. lia.
    - destruct (SH ltac:(lia)) as (SZ & _). apply ckb_unpoisoned; [lia | lia | lia | exact SZ]. }
  split; [exact R|].
  intros Hlt. destruct (SH ltac:(lia)) as (_ & RS). eapply rng_sub'; [exact RS|].
  pose proof (shr3_mono adr (adr + len - 1) ltac:(lia) ltac:(lia)) as M.
  unfold nshz. rewrite Z2Nat.id by lia. unfold shad, shadow_of, ASHOFF, SHB. lia.
Qed.

(** a table's zero shadow (ShadowA.shz0) as LibA/Shadow's shadow_bytes *)
Lemma ckb_tab : forall m P len, shz0 psegs m P len -> AddrA.img_hi <= shadow_of P ->
  shadow_bytes m (shadow_of P) (shadow_of P + Z.of_nat (nshz P len)) (fun _ => 0).
Proof.
  intros m P len H HI. unfold shz0, u8ro in H.
  pose proof (shadow_bytes_of_bytes_at asegs m (shadow_of P) (repeat (Z_to_bv 8 0) (nshz P len)) (fun _ => 0) H) as S.
  rewrite repeat_length in S. apply S.
  - apply no_image_asan. exact HI.
  - intros i Hi. rewrite nth_error_repeat by exact Hi. reflexivity.
Qed.

Lemma ckb_tabs : forall m, ck_tabsA m -> ck_sh m.
Proof.
  intros m (T1 & T2 & T3). unfold ck_sh.
  apply ckb_tab in T1; [| apply Z.leb_le; vm_compute; reflexivity].
  apply ckb_tab in T2; [| apply Z.leb_le; vm_compute; reflexivity].
  apply ckb_tab in T3; [| apply Z.leb_le; vm_compute; reflexivity].
  assert (E1 : shadow_of AddrA.d_crc_table = shad ACRCTAB) by (vm_compute; reflexivity).
  assert (E2 : shadow_of AddrA.d_crc_braid_table = shad ABRAID) by (vm_compute; reflexivity).
  assert (E3 : shadow_of AddrA.d_x2n_table = shad AX2N) by (vm_compute; reflexivity).
  assert (N1 : Z.of_nat (nshz AddrA.d_crc_table 1024) = 128) by (vm_compute; reflexivity).
  assert (N2 : Z.of_nat (nshz AddrA.d_crc_braid_table 4096) = 512) by (vm_compute; reflexivity).
  assert (N3 : Z.of_nat (nshz AddrA.d_x2n_table 128) = 16) by (vm_compute; reflexivity).
  rewrite E1, N1 in T1. rewrite E2, N2 in T2. rewrite E3, N3 in T3.
  split; [exact T1|]. split; [exact T2|exact T3].
Qed.

(** the site's footprint gives the 11-15 image, image-shadow and stack footprints *)
Lemma ckb_rng : forall RNG lo usp, ck_rngA RNG lo usp -> rng_aimg RNG /\ rng_aimg_sh RNG /\ rng RNG lo (usp - lo).
Proof.
  intros RNG lo usp (R1 & R2 & R3). split; [|split; [|exact R3]].
  - eapply rng_sub'; [exact R1|]. lia.
  - eapply rng_sub'; [exact R2|]. split; apply Z.leb_le; vm_compute; reflexivity.
Qed.

(** the 11-15 post, at sp = usp, is the site's *)
Lemma ckb_post : forall (FRAME : Z) (ra : word) (usp lo : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (res : Z) (m : word -> option byte) (ms : machine_state),
  0 <= usp < 2 ^ 64 -> ret_pc ra = ra ->
  CkAIface.ck_postA FRAME ra (Z_to_bv 64 usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res lo m ms ->
  ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res FRAME m ms.
Proof.
  intros FRAME ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res m ms U RP
    (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & E & MU & WM & MI & ST).
  rewrite unsigned_lit in MU by exact U. rewrite unsigned_lit in ST by exact U. rewrite RP in E.
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m'.
  split; [exact E|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|exact ST].
Qed.

(** the 11-15 leaf post (memory unchanged) is the site's post with an empty frame *)
Lemma ckb_leaf_post : forall (ra : word) (usp lo : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (res : Z) (m : word -> option byte) (ms : machine_state),
  ret_pc ra = ra -> mem_inv psegs m -> stk psegs m lo usp ->
  CkAIface.ck_leaf_postA ra (Z_to_bv 64 usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res m ms ->
  ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m ms.
Proof.
  intros ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res m ms RP MI ST
    (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & E).
  rewrite RP in E.
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m.
  split; [exact E|]. split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI|exact ST].
Qed.

Section CkCallAProof.
  (** the ASan checksum contracts (11-15 D17b/AU21e/CkA/CkAIface, ported unchanged; RULING     b: a premise until the
      CkA cone discharges them) *)
  Hypothesis CKA0 :
    crc32_z_stmtA /\ crc32_z_null_stmtA /\ crc32_stmtA /\ crc32_null_stmtA /\ crc32_combine_stmtA /\ crc32_combine_gen_stmtA
    /\ crc32_combine_op_stmtA /\ adler32_z_stmtA /\ adler32_z_null_stmtA /\ adler32_stmtA /\ adler32_null_stmtA
    /\ adler32_combine_stmtA.

  Theorem CkCallA_r2_proof : ck_callA_r2.
  Proof.
    destruct CKA0 as (Kcz & Kczn & Kc & Kcn & Kcomb & Kgen & Kop & Kaz & Kazn & Ka & Kan & Kacomb).
    constructor.
    - (* adler32_z *)
      intros RNG F fc ra usp a adr len lo bs m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        B L A1 A2 AR ST HL LS US DJ MI RA SB SH RG.
      assert (U : 0 <= usp < 2 ^ 64) by (destruct ST as (S0 & _ & _); lia).
      pose proof (unsigned_lit usp U) as SPU.
      destruct (ckb_rng RNG lo usp RG) as (RI & RIS & RS). destruct SB as (G1 & G2).
      eapply evtF_mono;
        [ eapply (Kaz RNG ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 len)
                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo a adr (map bv_unsigned bs))
        | intros ms' P; eapply ckb_post; [exact U | exact (ckb_ret ra RA) | exact P] ].
      + exact MI.
      + rewrite SPU. exact ST.
      + rewrite SPU. unfold CK_ADLER32Z_STACK. lia.
      + exact (ckb_khigh lo HL).
      + exact G1.
      + exact G2.
      + reflexivity.
      + exact AR.
      + reflexivity.
      + exact A1.
      + rewrite length_map, L, SPU. exact DJ.
      + rewrite length_map, L. reflexivity.
      + exact (ckb_buf RNG m adr len bs B L A1 A2 SH).
      + exact RI.
      + rewrite SPU. exact RS.
    - (* adler32 *)
      intros RNG F fc ra usp a adr len v lo bs m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        B L A1 A2 AR V VM ST HL LS US DJ MI RA SB SH RG.
      assert (U : 0 <= usp < 2 ^ 64) by (destruct ST as (S0 & _ & _); lia).
      pose proof (unsigned_lit usp U) as SPU.
      destruct (ckb_rng RNG lo usp RG) as (RI & RIS & RS). destruct SB as (G1 & G2).
      eapply evtF_mono;
        [ eapply (Ka RNG ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 v)
                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo a adr v (map bv_unsigned bs))
        | intros ms' P; eapply ckb_post; [exact U | exact (ckb_ret ra RA) | exact P] ].
      + exact MI.
      + rewrite SPU. exact ST.
      + rewrite SPU. unfold CK_ADLER32Z_STACK. lia.
      + exact (ckb_khigh lo HL).
      + exact G1.
      + exact G2.
      + reflexivity.
      + exact AR.
      + reflexivity.
      + exact A1.
      + rewrite length_map, L, SPU. exact DJ.
      + reflexivity.
      + exact V.
      + rewrite length_map, L. exact VM.
      + exact (ckb_buf RNG m adr len bs B L A1 A2 SH).
      + exact RI.
      + rewrite SPU. exact RS.
    - (* crc32_z *)
      intros RNG F fc ra usp c adr len lo bs m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        B L A1 A2 C ST HL LS US DJ MI RA SB TB SH RG.
      assert (U : 0 <= usp < 2 ^ 64) by (destruct ST as (S0 & _ & _); lia).
      pose proof (unsigned_lit usp U) as SPU.
      destruct (ckb_rng RNG lo usp RG) as (RI & RIS & RS). destruct SB as (G1 & G2).
      eapply evtF_mono;
        [ eapply (Kcz RNG ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 len)
                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo c adr (map bv_unsigned bs))
        | intros ms' P; eapply ckb_post; [exact U | exact (ckb_ret ra RA) | exact P] ].
      + exact MI.
      + rewrite SPU. exact ST.
      + rewrite SPU. unfold CK_CRC32Z_STACK. lia.
      + exact (ckb_khigh lo HL).
      + exact G1.
      + exact G2.
      + exact (ckb_tabs m TB).
      + reflexivity.
      + exact C.
      + reflexivity.
      + exact A1.
      + rewrite length_map, L, SPU. exact DJ.
      + rewrite length_map, L. reflexivity.
      + exact (ckb_buf RNG m adr len bs B L A1 A2 SH).
      + exact RI.
      + exact RIS.
      + rewrite SPU. exact RS.
    - (* crc32 *)
      intros RNG F fc ra usp c adr len v lo bs m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        B L A1 A2 C V VM ST HL LS US DJ MI RA SB TB SH RG.
      assert (U : 0 <= usp < 2 ^ 64) by (destruct ST as (S0 & _ & _); lia).
      pose proof (unsigned_lit usp U) as SPU.
      destruct (ckb_rng RNG lo usp RG) as (RI & RIS & RS). destruct SB as (G1 & G2).
      eapply evtF_mono;
        [ eapply (Kc RNG ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 v)
                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo c adr v (map bv_unsigned bs))
        | intros ms' P; eapply ckb_post; [exact U | exact (ckb_ret ra RA) | exact P] ].
      + exact MI.
      + rewrite SPU. exact ST.
      + rewrite SPU. unfold CK_CRC32Z_STACK. lia.
      + exact (ckb_khigh lo HL).
      + exact G1.
      + exact G2.
      + exact (ckb_tabs m TB).
      + reflexivity.
      + exact C.
      + reflexivity.
      + exact A1.
      + rewrite length_map, L, SPU. exact DJ.
      + reflexivity.
      + exact V.
      + rewrite length_map, L. exact VM.
      + exact (ckb_buf RNG m adr len bs B L A1 A2 SH).
      + exact RI.
      + exact RIS.
      + rewrite SPU. exact RS.
    - (* adler32_z (NULL) *)
      intros RNG F fc ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        ST HL LS US MI RA SB RG.
      assert (U : 0 <= usp < 2 ^ 64) by (destruct ST as (S0 & _ & _); lia).
      pose proof (unsigned_lit usp U) as SPU.
      destruct (ckb_rng RNG lo usp RG) as (RI & RIS & RS). destruct SB as (G1 & G2).
      eapply evtF_mono;
        [ eapply (Kazn RNG ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0)
                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo)
        | intros ms' P; eapply ckb_post; [exact U | exact (ckb_ret ra RA) | exact P] ].
      + exact MI.
      + rewrite SPU. exact ST.
      + rewrite SPU. unfold CK_ADLER32Z_STACK. lia.
      + exact (ckb_khigh lo HL).
      + exact G1.
      + exact G2.
      + reflexivity.
      + reflexivity.
      + exact RI.
      + rewrite SPU. exact RS.
    - (* adler32 (NULL) *)
      intros RNG F fc ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        ST HL LS US MI RA SB RG.
      assert (U : 0 <= usp < 2 ^ 64) by (destruct ST as (S0 & _ & _); lia).
      pose proof (unsigned_lit usp U) as SPU.
      destruct (ckb_rng RNG lo usp RG) as (RI & RIS & RS). destruct SB as (G1 & G2).
      eapply evtF_mono;
        [ eapply (Kan RNG ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0)
                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo)
        | intros ms' P; eapply ckb_post; [exact U | exact (ckb_ret ra RA) | exact P] ].
      + exact MI.
      + rewrite SPU. exact ST.
      + rewrite SPU. unfold CK_ADLER32Z_STACK. lia.
      + exact (ckb_khigh lo HL).
      + exact G1.
      + exact G2.
      + reflexivity.
      + reflexivity.
      + exact RI.
      + rewrite SPU. exact RS.
    - (* crc32_z (NULL) *)
      intros RNG F fc ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        ST HL LS US MI RA RG.
      assert (U : 0 <= usp < 2 ^ 64) by (destruct ST as (S0 & _ & _); lia).
      pose proof (unsigned_lit usp U) as SPU.
      destruct (ckb_rng RNG lo usp RG) as (RI & RIS & RS).
      eapply evtF_mono;
        [ eapply (Kczn RNG ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w
                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo)
        | intros ms' P; eapply ckb_post; [exact U | exact (ckb_ret ra RA) | exact P] ].
      + exact MI.
      + rewrite SPU. exact ST.
      + rewrite SPU. unfold CK_CRC32Z_STACK. lia.
      + exact (ckb_khigh lo HL).
      + reflexivity.
      + rewrite SPU. exact RS.
    - (* crc32 (NULL) *)
      intros RNG F fc ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        ST HL LS US MI RA RG.
      assert (U : 0 <= usp < 2 ^ 64) by (destruct ST as (S0 & _ & _); lia).
      pose proof (unsigned_lit usp U) as SPU.
      destruct (ckb_rng RNG lo usp RG) as (RI & RIS & RS).
      eapply evtF_mono;
        [ eapply (Kcn RNG ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w
                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo)
        | intros ms' P; eapply ckb_post; [exact U | exact (ckb_ret ra RA) | exact P] ].
      + exact MI.
      + rewrite SPU. exact ST.
      + rewrite SPU. unfold CK_CRC32Z_STACK. lia.
      + exact (ckb_khigh lo HL).
      + reflexivity.
      + rewrite SPU. exact RS.
    - (* crc32_combine *)
      intros RNG F fc ra usp crc1 crc2 len2 lo m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        R1 R2 R3 MI RA US ST HL LS SB TB RG.
      assert (U : 0 <= usp < 2 ^ 64) by (destruct ST as (S0 & _ & _); lia).
      pose proof (unsigned_lit usp U) as SPU.
      destruct (ckb_rng RNG lo usp RG) as (RI & RIS & RS). destruct SB as (G1 & G2).
      eapply evtF_mono;
        [ eapply (Kcomb RNG ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2)
                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo crc1 crc2 len2)
        | intros ms' P; eapply ckb_post; [exact U | exact (ckb_ret ra RA) | exact P] ].
      + exact MI.
      + rewrite SPU. exact ST.
      + rewrite SPU. unfold CK_COMBINE_STACK. lia.
      + exact (ckb_khigh lo HL).
      + exact G1.
      + exact G2.
      + exact (ckb_tabs m TB).
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + exact R1.
      + exact R2.
      + exact R3.
      + exact RI.
      + exact RIS.
      + rewrite SPU. exact RS.
    - (* crc32_combine_gen *)
      intros RNG F fc ra usp len2 lo m gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        R3 MI RA US ST HL LS SB TB RG.
      assert (U : 0 <= usp < 2 ^ 64) by (destruct ST as (S0 & _ & _); lia).
      pose proof (unsigned_lit usp U) as SPU.
      destruct (ckb_rng RNG lo usp RG) as (RI & RIS & RS). destruct SB as (G1 & G2).
      eapply evtF_mono;
        [ eapply (Kgen RNG ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w
                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo len2)
        | intros ms' P; eapply ckb_post; [exact U | exact (ckb_ret ra RA) | exact P] ].
      + exact MI.
      + rewrite SPU. exact ST.
      + rewrite SPU. unfold CK_GEN_STACK. lia.
      + exact (ckb_khigh lo HL).
      + exact G1.
      + exact G2.
      + exact (ckb_tabs m TB).
      + reflexivity.
      + exact R3.
      + exact RI.
      + exact RIS.
      + rewrite SPU. exact RS.
    - (* crc32_combine_op (a leaf) *)
      intros RNG F fc ra usp crc1 crc2 op lo m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        R1 R2 R3 R4 MI RA US ST HL LO.
      eapply evtF_mono;
        [ eapply (Kop RNG ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op)
                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m crc1 crc2 op)
        | intros ms' P; eapply ckb_leaf_post; [exact (ckb_ret ra RA) | exact MI | exact ST | exact P] ].
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + exact R1.
      + exact R2.
      + exact R3.
      + exact R4.
    - (* adler32_combine (a leaf) *)
      intros RNG F fc ra usp ad1 ad2 len2 lo m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        R1 R2 R3 MI RA US ST HL LO RIMG.
      eapply evtF_mono;
        [ eapply (Kacomb RNG ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 ad1) (Z_to_bv 64 ad2) (Z_to_bv 64 len2)
                    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m ad1 ad2 len2)
        | intros ms' P; eapply ckb_leaf_post; [exact (ckb_ret ra RA) | exact MI | exact ST | exact P] ].
      + exact MI.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + exact R1.
      + exact R2.
      + exact R3.
      + eapply rng_sub'; [exact RIMG|]. lia.
  Qed.
End CkCallAProof.

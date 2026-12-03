(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]




 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatSim StoreOk Frame Hoare RefMemcpyLib FuzzMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg U2Kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require Import CkStmtDU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module OH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.
Module OFM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.

(* ====================================================================== *)
(** ** kit: the old framework's side conditions from the tree framework's facts *)
(* ====================================================================== *)
Lemma store_ok_of_block : forall (M : word -> option byte) A (n : Z) junk,
  rw_cells psegs M A [CB (Z.to_nat n) junk] -> 0 <= n -> store_ok psegs M (wa A) (Z.to_nat n) = true.
Proof.
  intros M A n junk BLK Hn.
  pose proof (wr_at_store_ok psegs M A n 0 (Z.to_nat n) (rw_cells_wr_at _ _ _ _ n BLK ltac:(cbn [cells_size csize]; lia)) ltac:(lia) ltac:(lia)) as X.
  rewrite Z.add_0_r in X. exact X.
Qed.

(** the payload bytes, one [rdn] fact per index (old framework's [rdn]) *)
Lemma payload_rdn : forall (M : word -> option byte) D (bs : list byte),
  bytes_at psegs M D bs ->
  forall i, 0 <= i < Z.of_nat (length bs) -> exists b, OP.rdn psegs M (Z_to_bv 64 (D + i)) 1 = Some [b].
Proof.
  intros M D bs BY i Hi. rewrite rdn_conv.
  pose proof (bytes_at_rdn psegs M D bs (Z.to_nat i) 1 BY) as RD.
  rewrite Z2Nat.id in RD by lia. unfold wa in RD. rewrite RD by lia.
  destruct (skipn (Z.to_nat i) bs) as [|b rest] eqn:E.
  - exfalso. apply (f_equal (@length _)) in E. rewrite length_skipn in E. cbn in E. lia.
  - exists b. reflexivity.
Qed.

(** the old framework's byte VALUES are the tree framework's bytes *)
Lemma fm_bytes_at : forall (M : word -> option byte) D (bs : list byte),
  bytes_at psegs M D bs -> OFM.bytes_at psegs M D (length bs) = map bv_unsigned bs.
Proof.
  intros M D bs BY.
  assert (G : forall k, (k <= length bs)%nat -> OFM.bytes_at psegs M (D + Z.of_nat (length bs - k)) k = map bv_unsigned (skipn (length bs - k) bs)).
  { induction k as [|k IH]; intros Hk.
    - cbn [OFM.bytes_at]. rewrite skipn_all2 by lia. reflexivity.
    - cbn [OFM.bytes_at]. unfold OFM.byte_at. rewrite rdn_conv.
      pose proof (bytes_at_rdn psegs M D bs (length bs - S k) 1 BY ltac:(lia)) as RD. unfold wa in RD. rewrite RD.
      destruct (skipn (length bs - S k) bs) as [|b rest] eqn:E.
      { exfalso. apply (f_equal (@length _)) in E. rewrite length_skipn in E. cbn in E. lia. }
      cbn [firstn map]. f_equal.
      replace (D + Z.of_nat (length bs - S k) + 1) with (D + Z.of_nat (length bs - k)) by lia.
      rewrite (IH ltac:(lia)). f_equal.
      replace (length bs - k)%nat with (1 + (length bs - S k))%nat by lia.
      rewrite <- skipn_skipn, E. reflexivity. }
  pose proof (G (length bs) ltac:(lia)) as X. rewrite Nat.sub_diag in X. cbn [skipn Z.of_nat] in X. rewrite Z.add_0_r in X. exact X.
Qed.

Lemma img_okDU_of_mem_inv : forall m, mem_inv psegs m -> img_okDU m.
Proof. intros m MI i Hi. unfold DU_RO_LO, DU_RO_HI in Hi. apply (pristine_of_mem_inv m MI). lia. Qed.

(** the 31 [getr] equations of an [mkR] tree, as rewrite rules *)
Section GR.
Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
Local Notation RR := (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
Lemma gr1 : OP.getr RR 1 = x1. Proof. reflexivity. Qed.    Lemma gr2 : OP.getr RR 2 = x2. Proof. reflexivity. Qed.
Lemma gr3 : OP.getr RR 3 = x3. Proof. reflexivity. Qed.    Lemma gr4 : OP.getr RR 4 = x4. Proof. reflexivity. Qed.
Lemma gr8 : OP.getr RR 8 = x8. Proof. reflexivity. Qed.    Lemma gr9 : OP.getr RR 9 = x9. Proof. reflexivity. Qed.
Lemma gr10 : OP.getr RR 10 = x10. Proof. reflexivity. Qed.
Lemma gr18 : OP.getr RR 18 = x18. Proof. reflexivity. Qed. Lemma gr19 : OP.getr RR 19 = x19. Proof. reflexivity. Qed.
Lemma gr20 : OP.getr RR 20 = x20. Proof. reflexivity. Qed. Lemma gr21 : OP.getr RR 21 = x21. Proof. reflexivity. Qed.
Lemma gr22 : OP.getr RR 22 = x22. Proof. reflexivity. Qed. Lemma gr23 : OP.getr RR 23 = x23. Proof. reflexivity. Qed.
Lemma gr24 : OP.getr RR 24 = x24. Proof. reflexivity. Qed. Lemma gr25 : OP.getr RR 25 = x25. Proof. reflexivity. Qed.
Lemma gr26 : OP.getr RR 26 = x26. Proof. reflexivity. Qed. Lemma gr27 : OP.getr RR 27 = x27. Proof. reflexivity. Qed.
End GR.
Ltac grw H := rewrite ?gr1, ?gr2, ?gr3, ?gr4, ?gr8, ?gr9, ?gr10, ?gr18, ?gr19, ?gr20, ?gr21, ?gr22, ?gr23, ?gr24, ?gr25, ?gr26, ?gr27 in H.

(** [keeps_cs] between two full trees: the callee-saved registers are equal *)
Lemma keeps_cs_mkR : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                            y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word,
  OR.keeps_cs (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) ->
  y1 = x1 /\ y2 = x2 /\ y3 = x3 /\ y4 = x4 /\ y8 = x8 /\ y9 = x9 /\ y18 = x18 /\ y19 = x19 /\ y20 = x20 /\ y21 = x21
  /\ y22 = x22 /\ y23 = x23 /\ y24 = x24 /\ y25 = x25 /\ y26 = x26 /\ y27 = x27.
Proof.
  intros. unfold OR.keeps_cs, OR.callee_saved in H.
  repeat split;
  [ specialize (H 1%bv) | specialize (H 2%bv) | specialize (H 3%bv) | specialize (H 4%bv) | specialize (H 8%bv) | specialize (H 9%bv)
  | specialize (H 18%bv) | specialize (H 19%bv) | specialize (H 20%bv) | specialize (H 21%bv) | specialize (H 22%bv) | specialize (H 23%bv)
  | specialize (H 24%bv) | specialize (H 25%bv) | specialize (H 26%bv) | specialize (H 27%bv) ];
  (grw H; apply H; cbn [In]; tauto).
Qed.

(** the common post of a checksum call: a0 = the model value, the callee's frame [usp - fr, usp) munched, all else kept *)
Definition ck_post (ra : word) (usp lo : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (res fr : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F ra fc None m' (seg_rom psegs)
    /\ munch [(usp - fr, usp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo usp.

(* ====================================================================== *)
(** ** adler32_z / adler32 *)
(* ====================================================================== *)
Lemma adler32_z_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp a adr len lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= a < 2^64 ->
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 128 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 128) ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_model a (map bv_unsigned bs)) 128 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_ADLER32_Z) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp a adr len lo bs m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros BY LEN ADR1 AB RA ST GT LO U64 BELOW MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_adler32_z CK R0 m (seg_rom psegs) ra usp a adr len
                eq_refl RET eq_refl eq_refl eq_refl eq_refl RA ADR1 ltac:(lia) AB ltac:(lia)) as Y.
  specialize (Y ltac:(apply (store_ok_of_stk m lo usp (usp - 128) 128%nat ST); lia) BELOW (img_okDU_of_mem_inv m MI)).
  specialize (Y ltac:(intros i Hi; apply (payload_rdn m adr bs BY); lia)).
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_ADLER32_Z = (((waddr! AddrU.f_adler32_z))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  rewrite <- LEN, Nat2Z.id, (fm_bytes_at m adr bs BY).
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU.
  rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 128 + 128) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.



Lemma adler32_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp a adr len v lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= a < 2^64 ->
  0 <= v < 2^64 -> v mod 2^32 = len ->
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 128 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 128) ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_model a (map bv_unsigned bs)) 128 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_ADLER32) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp a adr len v lo bs m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros BY LEN ADR1 AB XA V64 VMOD ST GT LO U64 BELOW MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_adler32 CK R0 m (seg_rom psegs) ra usp a adr v len
                eq_refl RET eq_refl eq_refl eq_refl eq_refl V64 VMOD XA ADR1 AB ltac:(lia)) as Y.
  specialize (Y ltac:(apply (store_ok_of_stk m lo usp (usp - 128) 128%nat ST); lia) BELOW (img_okDU_of_mem_inv m MI)).
  specialize (Y ltac:(intros i Hi; apply (payload_rdn m adr bs BY); lia)).
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_ADLER32 = (((waddr! AddrU.f_adler32))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  rewrite <- LEN, Nat2Z.id, (fm_bytes_at m adr bs BY).
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 128 + 128) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma crc32_z_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp c adr len lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= c < 2^64 ->
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 112 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 112) ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_z_model adr c (map bv_unsigned bs)) 112 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32_Z) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp c adr len lo bs m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros BY LEN ADR1 AB XA ST GT LO U64 BELOW MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32_z CK R0 m (seg_rom psegs) ra usp c adr len
                eq_refl RET eq_refl eq_refl eq_refl eq_refl XA ADR1 ltac:(lia) AB ltac:(lia)) as Y.
  specialize (Y ltac:(apply (store_ok_of_stk m lo usp (usp - 112) 112%nat ST); lia) (fun Hl => or_introl (BELOW Hl)) (img_okDU_of_mem_inv m MI)).
  specialize (Y ltac:(intros i Hi; apply (payload_rdn m adr bs BY); lia)).
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_CRC32_Z = (((waddr! AddrU.f_crc32_z))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  rewrite <- LEN, Nat2Z.id, (fm_bytes_at m adr bs BY).
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 112 + 112) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma crc32_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp c adr len v lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= c < 2^64 ->
  0 <= v < 2^64 -> v mod 2^32 = len ->
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 112 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 112) ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_z_model adr c (map bv_unsigned bs)) 112 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp c adr len v lo bs m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros BY LEN ADR1 AB XA V64 VMOD ST GT LO U64 BELOW MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32 CK R0 m (seg_rom psegs) ra usp c adr v len
                eq_refl RET eq_refl eq_refl eq_refl eq_refl V64 VMOD XA ADR1 AB ltac:(lia)) as Y.
  specialize (Y ltac:(apply (store_ok_of_stk m lo usp (usp - 112) 112%nat ST); lia) (fun Hl => or_introl (BELOW Hl)) (img_okDU_of_mem_inv m MI)).
  specialize (Y ltac:(intros i Hi; apply (payload_rdn m adr bs BY); lia)).
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_CRC32 = (((waddr! AddrU.f_crc32))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  rewrite <- LEN, Nat2Z.id, (fm_bytes_at m adr bs BY).
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 112 + 112) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma adler32_z_null_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 128 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 128 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_ADLER32_Z) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros ST GT LO U64 MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_adler32_z_null CK R0 m (seg_rom psegs) ra usp eq_refl RET eq_refl eq_refl eq_refl ltac:(lia)
                ltac:(apply (store_ok_of_stk m lo usp (usp - 128) 128%nat ST); lia)) as Y.
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_ADLER32_Z = (((waddr! AddrU.f_adler32_z))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 128 + 128) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma adler32_null_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 128 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 128 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_ADLER32) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros ST GT LO U64 MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_adler32_null CK R0 m (seg_rom psegs) ra usp eq_refl RET eq_refl eq_refl eq_refl ltac:(lia)
                ltac:(apply (store_ok_of_stk m lo usp (usp - 128) 128%nat ST); lia)) as Y.
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_ADLER32 = (((waddr! AddrU.f_adler32))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 128 + 128) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma crc32_z_null_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 112 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 112 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32_Z) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros ST GT LO U64 MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32_z_null CK R0 m (seg_rom psegs) ra usp eq_refl RET eq_refl eq_refl ltac:(lia)
                ltac:(apply (store_ok_of_stk m lo usp (usp - 112) 112%nat ST); lia)) as Y.
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_CRC32_Z = (((waddr! AddrU.f_crc32_z))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 112 + 112) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma crc32_null_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> AddrU.img_hi <= lo -> lo + 112 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 112 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros ST GT LO U64 MI RET.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32_null CK R0 m (seg_rom psegs) ra usp eq_refl RET eq_refl eq_refl ltac:(lia)
                ltac:(apply (store_ok_of_stk m lo usp (usp - 112) 112%nat ST); lia)) as Y.
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 DU_CRC32 = (((waddr! AddrU.f_crc32))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  pose proof (munch_of_frame_mod m m' _ FM) as [MU WM]. cbn [fm_ivs map fst snd] in MU. rewrite unsigned_lit in MU by lia.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 112 + 112) with usp in MU by lia; exact MU|]. split; [exact WM|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros x Hx; cbn [outside]; lia|].
  eapply stk_wmono; [exact ST| exact GT| exact WM].
Qed.

Lemma crc32_combine_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp crc1 crc2 len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> OH.ret_ok ra -> usp < 2^64 -> stk psegs m lo usp -> AddrU.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine crc1 crc2 len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32_COMBINE) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp crc1 crc2 len2 lo m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros H0 H1 H2 MI RET U64 ST GT LOU.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32_combine CK R0 m (seg_rom psegs) ra crc1 crc2 len2 eq_refl RET eq_refl eq_refl eq_refl H0 H1 H2 (img_okDU_of_mem_inv m MI)) as Y.
  destruct Y as (R' & RUN & G10 & KCS).
  assert (EPC : Z_to_bv 64 DU_CRC32_COMBINE = (((waddr! AddrU.f_crc32_combine))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI| exact ST].
Qed.

Lemma crc32_combine_gen_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> OH.ret_ok ra -> usp < 2^64 -> stk psegs m lo usp -> AddrU.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine_gen len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32_COMBINE_GEN) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp len2 lo m gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros H0 MI RET U64 ST GT LOU.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32_combine_gen CK R0 m (seg_rom psegs) ra len2 eq_refl RET eq_refl H0 (img_okDU_of_mem_inv m MI)) as Y.
  destruct Y as (R' & RUN & G10 & KCS).
  assert (EPC : Z_to_bv 64 DU_CRC32_COMBINE_GEN = (((waddr! AddrU.f_crc32_combine_gen))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI| exact ST].
Qed.

Lemma crc32_combine_op_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp crc1 crc2 op lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
  mem_inv psegs m -> OH.ret_ok ra -> usp < 2^64 -> stk psegs m lo usp -> AddrU.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine_op crc1 crc2 op) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_CRC32_COMBINE_OP) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp crc1 crc2 op lo m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros H0 H1 H2 H3 MI RET U64 ST GT LOU.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_crc32_combine_op CK R0 m (seg_rom psegs) ra crc1 crc2 op eq_refl RET eq_refl eq_refl eq_refl H0 H1 H2 H3) as Y.
  destruct Y as (R' & RUN & G10 & KCS).
  assert (EPC : Z_to_bv 64 DU_CRC32_COMBINE_OP = (((waddr! AddrU.f_crc32_combine_op))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI| exact ST].
Qed.

Lemma adler32_combine_evt : forall (F : bvmap 5 word) (fc : bv 32), @ck_libDU (OP.mkFP F fc) ->
  forall (ra : word) (usp a1 a2 len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= a1 < 2 ^ 64 -> 0 <= a2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> OH.ret_ok ra -> usp < 2^64 -> stk psegs m lo usp -> AddrU.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_combine_model a1 a2 len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a1) (Z_to_bv 64 a2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DU_ADLER32_COMBINE) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp a1 a2 len2 lo m gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros H0 H1 H2 MI RET U64 ST GT LOU.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a1) (Z_to_bv 64 a2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (ck_adler32_combine CK R0 m (seg_rom psegs) ra a1 a2 len2 eq_refl RET eq_refl eq_refl eq_refl H0 H1 H2 (img_okDU_of_mem_inv m MI)) as Y.
  destruct Y as (R' & RUN & G10 & KCS).
  assert (EPC : Z_to_bv 64 DU_ADLER32_COMBINE = (((waddr! AddrU.f_adler32_combine))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. grw G10. subst R0. apply keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  unfold ck_post. do 15 eexists. split; [reflexivity|].
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI| exact ST].
Qed.


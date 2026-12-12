(* r9 (      ,           ;       's way (A),             's word after          ): ADDITIVE over r8          (every
   r8 line stands): AT THE END the four names of the patched arm 0 walk's image-free part that the stage site's
   texts cite (A_stgHA, A_stgSA, A_stageA): `checkNA`, `checkNA_sound`, `i1_vA`, `set_pc_idIA`: the patched
   Both/DUA/Sp/A_tr_IA.v l.45-58, word for word, U_u8 by its Orig path (the bytes of       's A_stgHA s4-d2         
   l.38-48). `set_pc_idIA` states what this kit's `set_pc_idA` (from A_tr_NA) states: both names stand, so that a
   citer of either needs no change. *)
(* r8 (      ,           ;       's ask through             ): ADDITIVE over r7          (every r7 line stands): AT
   THE END `remu_litS` and `a6_eqS`: arm 27's two image-free helpers (the patched DUA/Sp/A27_segA.v ca1b07c6 l.62-70,
   l.72-86, byte ranges, under kit names;       's `remu_lit27` / `a6_eq27`). *)
(* Orig/DUA/Sp/ASegKitA.v r2 (r1          + in part B: iwb5S (the window bits of arms 14 and 15) and the inlined read's walk in two halves rd_hit0S / rd_hit1S; NOTHING OF r1 IS CHANGED) ; r1 = (r0          + THREE PATCHED PIECES for arm 15: A_tr_RS5A's r2_scanA, A_tr_RS3A's bv_lts_smallA, A_tr_RS2A's land7_mod8A; and in part B flag_vmc_nb0S / flag_val_nb0S; NOTHING OF r0 IS CHANGED) (      ,           ; OWNER        by             's rulings of           and           on
   the team board): THE ONE HOME OF THE IMAGE-FREE HELPERS OF THE DEAD PATCHED SEGMENT TEXTS. The patched image's
   segment texts walk dsl_step (and its callee dsl_flag), which the ORIGINAL ASan image does not have: there the
   arms are inlined in target_run, and each arm's owner writes its own segment text. What those patched texts held
   that names NO code point, register or address of the patched image lives here, ONCE, under its patched name,
   COPIED BYTE FOR BYTE (tool                           each piece is a line range of the laid patched text, with
   the source's md5 in the line before it). A DEFINITION IS NEVER COPIED INTO AN ARM TEXT: an arm text Requires
   this text.
   PART A (verbatim), in this order:
     A7_segA    snez_int_nzA, frameA_facts, shr3_leA, Ltac brF_t0, Ltac sh1
     A8_segA    hset_findA, hset_findA_some, zeros_nthA, Ltac shz_rd, shr3_rngA, lbu_le8_0A, Ltac shk, set_nth_mid,
                land_m257A
     A5_segA    land255A, chk_rangeA, chk_rangeA_ok, mod259_exprA, mod259_exprA_eq, chain_exprA, chain_exprA_eq
     A_flag     lts_land7, sxb_small
     A_tr_18A   c8_split1A, wb_of_byteA, sext_smallA
     A_tr_20A   inf_flushA, shr3_rng14_20, u16_cases20, Ltac u16_eq20, lts_land7p3_20, Ltac byte_eq20, Ltac modk_fix20
     A_tr_20B   push_res20, push_res20_eq
     A_tr_NA    hdrop_scanA, hdrop_scanA_some, land15_mod16A ; n_kindA, n_v1A, n_v2A, n_WA, set_pc_idA
     A_tr_RS5A  r2_scanA (the inlined dsl_hset's scan for an inflate handle: kind 4 and the pointer)
     A_tr_RS3A  bv_lts_smallA
     A_tr_RS2A  land7_mod8A
   PART B (NEW, written for the original image; not in any patched text; names end in S): lor_shl8S, zsblkS,
     flag_vmc_nb0S, flag_val_nb0S (the flag of an EMPTY reservoir in the terms of the byte read), iwb5S,
     Ltac rd_hit0S / rd_hit1S (rd_hitS in two halves),
     Ltac modk_fixS, and THE WALK OF AN INLINED BYTE READ as tactics (rd_preS, rd_shzS, rd_hitS, rd_slowS, rd_missS,
     rd_rwS): see the comment at part B's head.
   A helper you miss here: one line to        with its patched text and lines; it is added verbatim.
   An importing text needs `Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.` as the arm texts have. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
(*           r2 (claim               ;                      +          ,    ): the 11-15 import of D17b/DU/Sp U_u8 U_u32
   H_flag becomes         's D17b/DUA/Tr2/Sp/H_flagP, the one import point that re-exports      's U_u8, U_u32, H_u16,
   Tr2/Sites/dsl_flag_spec_r2 and Tr2/Sp/P_aflag (u8_* / obyte / u32_* / u16_* / flag_* / srliw1_small) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ASegKitA () := KReplay.lz_vm "##,mK47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3DUA3Tr22Sp8ASegKitA:chk_rangeA!tE,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3eqb!tfu<mod259_exprA!tJ<6moduloK!u0?2!sD=8positive01!sKG!spH3!t{=to_nat!t{@1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(* PART A: VERBATIM FROM THE LAID PATCHED TEXTS (            's tree F/lead/tree) *)
(* ===================================================================== *)
(* ---- VERBATIM from DUA/Sp/A7_segA.v l.48-87 (            ) ---- *)
(** [snez] of a nonzero int as the stepper renders it (its 64-bit mask) *)
Lemma snez_int_nzA : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.b2z (0 <? r mod 18446744073709551616) = 1.
Proof.
  intros r Hr NZ. change 18446744073709551616 with (2 ^ 64).
  assert (POS : 0 < r mod 2 ^ 64).
  { destruct (Z.lt_ge_cases r 0).
    - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) POS). reflexivity.
Qed.

(** dsl_step's frame [B, B + 512) in LowMem or HighMem: its bounds and its shadow apart from it (for the store kit) *)
Lemma frameA_facts : forall B, amem_rng B 512 ->
  0 <= B /\ B + 512 <= 2 ^ 47 /\ 0 <= Z.shiftr B 3 /\ 8 * Z.shiftr B 3 <= B
  /\ (Z.shiftr B 3 + SHB + 64 <= B \/ B + 512 <= Z.shiftr B 3 + SHB).
Proof.
  intros B H. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  change (2 ^ 47) with 140737488355328 in *. destruct H as [H|H]; Z.div_mod_to_equations; lia.
Qed.

Lemma shr3_leA : forall x, 0 <= x -> 0 <= Z.shiftr x 3 /\ 8 * Z.shiftr x 3 <= x.
Proof.
  intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
  apply Z.mul_div_le. lia.
Qed.

(* a shadow check's beqz on a literal 0 byte: zstep may already have taken it *)
Ltac brF_t0 K :=
  first [ brF_t K; try clear K
        | lazymatch goal with |- evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (evtF s r q (MS R Fr a x y z w)) end
        | idtac ].

(* a read fact for a one-byte shadow cell (the u8ro form of ShadowA) *)
Ltac sh1 H :=
  lazymatch type of H with u8ro ?segs ?m ?A [?b] =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m A [b] 0 b (wa A) H eq_refl ltac:(lia) ltac:(rewrite Z.add_0_r; reflexivity)) as RD
  end.

(* ---- VERBATIM from DUA/Sp/A8_segA.v l.48-112 (            ) ---- *)
(** the inlined dsl_hset's scan: the first slot from [t] of kind K_DEF (3) holding [pv] *)
Fixpoint hset_findA (hs : list (Z * Z * Z)) (t : Z) (c : nat) (pv : Z) : option Z :=
  match c with
  | O => None
  | S c' => match nth_error hs (Z.to_nat t) with
            | Some (k, p, _) => if (k =? 3) && (p =? pv) then Some t else hset_findA hs (t + 1) c' pv
            | None => None
            end
  end.

Lemma hset_findA_some : forall hs t c pv slot, hset_findA hs t c pv = Some slot ->
  t <= slot /\ slot < t + Z.of_nat c /\ exists n, nth_error hs (Z.to_nat slot) = Some (3, pv, n).
Proof.
  intros hs t c pv. revert t. induction c as [|c IH]; intros t slot H; cbn [hset_findA] in H; [discriminate|].
  destruct (nth_error hs (Z.to_nat t)) as [[[k p] n]|] eqn:E; [| discriminate].
  destruct (Z.eqb_spec k 3) as [->|NK]; destruct (Z.eqb_spec p pv) as [->|NP]; cbn [andb] in H.
  - injection H as <-. split; [lia|]. split; [lia|]. exists n. exact E.
  - destruct (IH _ _ H) as (A & B & C). split; [lia|]. split; [lia| exact C].
  - destruct (IH _ _ H) as (A & B & C). split; [lia|]. split; [lia| exact C].
  - destruct (IH _ _ H) as (A & B & C). split; [lia|]. split; [lia| exact C].
Qed.

(* an explicit read fact for the shadow byte at granule offset k of a zero-shadow region H (u8ro base zeros), as
   DUA/A_u16's shz_rd *)
Lemma zeros_nthA : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.
Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthA n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

(* the shadow granule of a field at offset c <= 72 of a block at x lies among the block's first 10 shadow bytes *)
Lemma shr3_rngA : forall x c, 0 <= x -> 0 <= c <= 72 -> Z.shiftr x 3 <= Z.shiftr (x + c) 3 < Z.shiftr x 3 + 10.
Proof.
  intros x c Hx Hc. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(* lbu of the low byte of an le8 cell, as the footprint stepper leaves it *)
Lemma lbu_le8_0A : forall hn,
  bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 0 (le8 (wz hn))))))) = hn mod 256.
Proof.
  intros hn. rewrite le8_Z_to_bv. cbn [Z_to_le_bytes skipn firstn]. rewrite zext_extract_byte. unfold zxb.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 8) with 8. change (Z.of_N 64) with 64.
  rewrite (Z.mod_small (hn mod 2 ^ 8) (2 ^ 64)) by (pose proof (Z.mod_pos_bound hn (2 ^ 8) ltac:(lia)); lia).
  reflexivity.
Qed.

(* a shadow check's bnez on a literal 0 byte (lb or lbu): not taken *)
Ltac shk :=
  first [ if_false
        | lazymatch goal with |- evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (evtF s r q (MS R Fr b x y z w)) end
        | idtac ].

Lemma set_nth_mid {A} : forall (pre post : list A) e v, set_nth (length pre) (pre ++ e :: post) v = pre ++ v :: post.
Proof. induction pre as [|x pre IH]; intros post e v; [reflexivity|]. cbn [length app set_nth]. rewrite IH. reflexivity. Qed.

Lemma land_m257A : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

(* ---- VERBATIM from DUA/Sp/A5_segA.v l.47-82 (            ) ---- *)
(* lbu ; zext.b of a byte, as the footprint stepper renders it *)
Lemma land255A : forall x, 0 <= x < 256 -> Z.land x 255 = x.
Proof.
  intros x Hx. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. change (2 ^ 8) with 256. lia.
Qed.

(** an exhaustive check over [x, x + k) *)
Fixpoint chk_rangeA (f : Z -> bool) (k : nat) (x : Z) : bool :=
  match k with O => true | S k' => f x && chk_rangeA f k' (x + 1) end.
Lemma chk_rangeA_ok : forall f k x, chk_rangeA f k x = true -> forall y, x <= y < x + Z.of_nat k -> f y = true.
Proof.
  intros f k. induction k as [|k IH]; intros x H y Hy; [lia|].
  cbn [chk_rangeA] in H. apply andb_true_iff in H as [H1 H2].
  destruct (Z.eq_dec y x) as [->|NE]; [exact H1|]. apply (IH (x + 1) H2). lia.
Qed.

(** clang's "x % 259" for a u16 (and 0xffff ; mul 64777 ; srli 24 ; mul 259 ; sub ; and 0xffff) as the stepper renders it *)
Definition mod259_exprA (x : Z) : Z :=
  Z.land ((x - (Z.shiftr ((Z.land x 65535 * 64777) mod 18446744073709551616) 24 * 259) mod 18446744073709551616)
            mod 18446744073709551616) 65535.
(*           r2 speed (    ): the 65536-value check of mod259_exprA_eq in two halves, each with its own Qed (the
   one-piece check took 2.26 s user in its tactic and 2.25 s in its Qed) *)
Lemma mod259_chk0S : chk_rangeA (fun y => mod259_exprA y =? y mod 259) (Z.to_nat 32768) 0 = true.
Proof. ltac2:(KReplay.run1z (kr_t_ASegKitA ()) [] "##%Xp%1p'2g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Ag003_g004<f0O1g005[f0g006;S12g006YS13Q13g007>S14Q!s%1g007cO1!s$,S15!s1&2O2i201ypB0120g008HQ12Q!si4!s%-5!sp/!s$,g008hO3Q11O3do").
Qed.
Lemma mod259_chk1S : chk_rangeA (fun y => mod259_exprA y =? y mod 259) (Z.to_nat 32768) 32768 = true.
Proof. ltac2:(KReplay.run1z (kr_t_ASegKitA ()) [] "##%Yp%1p'2g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Ag003_g004<f0O1g005[f0g006;S12g006YS13Q13g007>S14Q!s%1g007cO1!s$,S15!s1&2O2i201ypB0120g008HQ12Q!si4!s%-5!sp/!sx,6O1Q16O3Q11O3do").
Qed.
Lemma mod259_exprA_eq : forall x, 0 <= x < 65536 -> mod259_exprA x = x mod 259.
Proof.
  intros x Hx. apply Z.eqb_eq.
  pose proof mod259_chk0S as C0. pose proof mod259_chk1S as C1.
  destruct (Z.lt_ge_cases x 32768).
  - apply (chk_rangeA_ok (fun y => mod259_exprA y =? y mod 259) (Z.to_nat 32768) 0 C0).
    rewrite Z2Nat.id by lia. lia.
  - apply (chk_rangeA_ok (fun y => mod259_exprA y =? y mod 259) (Z.to_nat 32768) 32768 C1).
    rewrite Z2Nat.id by lia. lia.
Qed.

(** clang's "1 + b % 128" for a byte (sltiu 128 ; addi -1 ; andi -128 ; add ; zext.h ; addi 1) as the stepper renders it *)
Definition chain_exprA (b : Z) : Z :=
  ((b + Z.land ((Z.b2z (b <? 128) + -1) mod 18446744073709551616) 18446744073709551488) mod 18446744073709551616)
    mod 65536 + 1.
Lemma chain_exprA_eq : forall b, 0 <= b < 256 -> chain_exprA b = b mod 128 + 1.
Proof.
  intros b Hb. apply Z.eqb_eq. apply (byte_cases (fun x => chain_exprA x =? x mod 128 + 1)); [vm_compute; reflexivity| exact Hb].
Qed.

(* ---- VERBATIM from DUA/Sp/A_flag.v l.24-46 (            ) ---- *)
(* the partial-granule check (x & 7) < k, as blt sees it, from ShadowA.addr_ok *)
Lemma lts_land7 : forall x k, 0 <= x < 2 ^ 64 -> 1 <= k <= 7 -> x mod 8 < k ->
  bv_lts (Z_to_bv 64 (Z.land x 7)) (Z_to_bv 64 k) = true.
Proof.
  intros x k Hx Hk Hm. unfold bv_lts.
  assert (E : Z.land x 7 = x mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  rewrite E.
  assert (U1 : bv_unsigned (Z_to_bv 64 (x mod 8)) = x mod 8)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; Z.div_mod_to_equations; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

(* lb of a shadow byte k (0 <= k < 128) leaves k *)
Lemma sxb_small : forall k, 0 <= k < 128 -> sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

(* ---- VERBATIM from DUA/Sp/A_tr_18A.v l.78-102 (            ) ---- *)
(** a word cell seen as its low byte and the seven others, for an [lbu] of the low byte (U's H_reset.c8_split1) *)
Lemma c8_split1A : forall segs m A (w : word),
  rw_cells segs m A [C8 w] -> rw_cells segs m A [CB 1 [Z_to_bv 8 (bv_unsigned w)]; CB 7 (Z_to_le_bytes 7 (Z.shiftr (bv_unsigned w) 8))].
Proof.
  intros segs m A w H. eapply InitMem.rw_cells_recast; [exact H| | |].
  - cbn. repeat split; try reflexivity; try apply length_Z_to_le_bytes.
  - cbn [cells_bytes cbytes app]. unfold le8, word_to_le_bytes. cbn [Z_to_le_bytes]. rewrite app_nil_r. reflexivity.
  - reflexivity.
Qed.

(** hn's low byte, less the bias, as the stepper renders the lbu (U's H_reset.wb_of_byte) *)
Lemma wb_of_byteA : forall n, 0 <= n < 2^64 -> bv_unsigned (Z_to_bv 8 (bv_wrap 64 n)) + -64 = DslZlib.WB_OF n.
Proof.
  intros n Hn. unfold DslZlib.WB_OF, DslZlib.WB_BIAS. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 64) with (2^64). change (bv_modulus 8) with (2^8). rewrite (Z.mod_small n (2^64)) by lia.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. lia.
Qed.

(** sext.w of a small nonnegative int *)
Lemma sext_smallA : forall x, 0 <= x < 2^31 -> bv_swrap 32 (x + 0) = x.
Proof.
  intros x Hx. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31).
  change (bv_modulus 32) with (2^32). rewrite Z.mod_small by lia. lia.
Qed.

(* ---- VERBATIM from DUA/Sp/A_tr_20A.v l.49-95 (            ) ---- *)
(** dsl.c's inflate flush table: Z_NO_FLUSH, Z_SYNC_FLUSH, Z_FINISH, Z_BLOCK, Z_TREES *)
Definition inf_flushA (fl : Z) : Z := match fl with 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | _ => 6 end.

(* the shadow granule of a field at offset c <= 104 of a block at x lies among the block's first 14 shadow bytes *)
Lemma shr3_rng14_20 : forall x c, 0 <= x -> 0 <= c <= 104 -> Z.shiftr x 3 <= Z.shiftr (x + c) 3 < Z.shiftr x 3 + 14.
Proof.
  intros x c Hx Hc. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma u16_cases20 : forall (f : Z -> bool), zforallb (Z.to_nat 65536) 0 f = true -> forall c0, 0 <= c0 < 65536 -> f c0 = true.
Proof. intros f H c0 Hc. apply (zforallb_spec (Z.to_nat 65536) 0 f H). rewrite Z2Nat.id by lia. lia. Qed.
(* an equation between two expressions in a u16 [vv] (Hv), by deciding all 65536 cases *)
Ltac u16_eq20 vv Hv :=
  apply Z.eqb_eq;
  lazymatch goal with |- ?G = true =>
    let H := eval pattern vv in G in
    lazymatch H with ?f vv => exact (u16_cases20 f ltac:(vm_compute; reflexivity) vv Hv) end
  end.

(* the partial-granule test of a 4-byte access, (x & 7) + 3 < k, as bge sees it *)
Lemma lts_land7p3_20 : forall x k, 0 <= x < 2 ^ 64 -> 1 <= k <= 7 -> x mod 8 + 3 < k ->
  bv_lts (Z_to_bv 64 (Z.land x 7 + 3)) (Z_to_bv 64 k) = true.
Proof.
  intros x k Hx Hk Hm. unfold bv_lts.
  assert (E : Z.land x 7 = x mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  rewrite E.
  assert (U1 : bv_unsigned (Z_to_bv 64 (x mod 8 + 3)) = x mod 8 + 3)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; Z.div_mod_to_equations; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

(* an equation between two expressions in a byte [bb] (0 <= bb < 256, Hb), by deciding all 256 cases *)
Ltac byte_eq20 bb Hb :=
  apply Z.eqb_eq;
  lazymatch goal with |- ?G = true =>
    let H := eval pattern bb in G in
    lazymatch H with ?f bb => exact (byte_cases f ltac:(vm_compute; reflexivity) bb Hb) end
  end.
(* the stepper's rendering of clang's "b % k" (a byte, ending in zext.b) in the goal, rewritten to bv_unsigned b mod k *)
Ltac modk_fix20 b BR k :=
  lazymatch goal with |- context [wz (Z.land ?e 255)] =>
    replace (Z.land e 255) with (bv_unsigned b mod k)
      by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; byte_eq20 bb Hb) end.

(* ---- VERBATIM from DUA/Sp/A_tr_20B.v l.41-55 (            ) ---- *)
(** the result sltiu / xori compute: 0 for Z_OK and Z_STREAM_END, else 1 *)
Definition push_res20 (rcv : Z) : Z := if (0 <=? rcv) && (rcv <? 2) then 0 else 1.

Lemma push_res20_eq : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.lxor (Z.b2z (rcv mod 18446744073709551616 <? 2)) 1 = push_res20 rcv.
Proof.
  intros rcv R. unfold push_res20.
  destruct (Z.leb_spec 0 rcv) as [P|N].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec rcv 2); reflexivity.
  - replace (rcv mod 18446744073709551616) with (rcv + 18446744073709551616)
      by (rewrite <- (Z.mod_small (rcv + 18446744073709551616) 18446744073709551616) by lia;
          rewrite <- Zplus_mod_idemp_r, Z_mod_same_full, Z.add_0_r; reflexivity).
    replace (rcv + 18446744073709551616 <? 2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

(* ---- VERBATIM from DUA/Sp/A_tr_NA.v l.32-53 (            ) ---- *)
Fixpoint hdrop_scanA (hs : list (Z * Z * Z)) (t : Z) (c : nat) (kind : Z) : option Z :=
  match c with
  | O => None
  | S c' => match nth_error hs (Z.to_nat (t mod 16)) with
            | Some (k, _, _) => if k =? kind then Some (t mod 16) else hdrop_scanA hs (t + 1) c' kind
            | None => None
            end
  end.

Lemma hdrop_scanA_some : forall hs t c kind slot, hdrop_scanA hs t c kind = Some slot ->
  0 <= slot < 16 /\ exists p n, nth_error hs (Z.to_nat slot) = Some (kind, p, n).
Proof.
  intros hs t c kind. revert t. induction c as [|c IH]; intros t slot H; cbn [hdrop_scanA] in H; [discriminate|].
  destruct (nth_error hs (Z.to_nat (t mod 16))) as [[[k p] n]|] eqn:E; [| discriminate].
  destruct (Z.eqb_spec k kind) as [->|NE].
  - injection H as <-. split; [apply Z.mod_pos_bound; lia|]. exists p, n. exact E.
  - exact (IH _ _ H).
Qed.

Lemma land15_mod16A : forall t, 0 <= t -> Z.land t 15 = t mod 16.
Proof. intros t Ht. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.

(* ---- VERBATIM from DUA/Sp/A_tr_NA.v l.141-149 (            ) ---- *)
(** the kind op_end drops: K_DEF (3) when the flag is set, else K_INF (4), as the code computes it (seqz ; addi 3) *)
Definition n_kindA (flag : Z) : Z := Z.b2z (flag =? 0) + 3.
Definition n_v1A (v : vmc) (P : list byte) : vmc := flag_vmc v P.
Definition n_v2A (v : vmc) (P : list byte) : vmc := set_pc (n_v1A v P) (u8_pc (n_v1A v P)).
Definition n_WA (sp vA : Z) : list (Z * Z) := [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 16, sp)].

Lemma set_pc_idA : forall v, set_pc v (mv_pc v) = v.
Proof. intros []. reflexivity. Qed.

(* ---- VERBATIM from DUA/Sp/A_tr_RS5A.v l.34-43 (            ) ---- *)
(** the first slot among i .. i + c - 1 holding kind 4 and pointer d *)
Fixpoint r2_scanA (hs : list (Z * Z * Z)) (d : Z) (i c : nat) : option nat :=
  match c with
  | O => None
  | S c' => match nth_error hs i with
            | Some (k, p, _) => if (k =? 4) && (p =? d) then Some i else r2_scanA hs d (S i) c'
            | None => None
            end
  end.

(* ---- VERBATIM from DUA/Sp/A_tr_RS3A.v l.30-35 (            ) ---- *)
Lemma bv_lts_smallA : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed, !unsigned_lit by lia.
  destruct (Z.ltb_spec0 a (2^63)); destruct (Z.ltb_spec0 b (2^63)); lia.
Qed.

(* ---- VERBATIM from DUA/Sp/A_tr_RS2A.v l.33-35 (            ) ---- *)
Lemma land7_mod8A : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

(* ---- VERBATIM from DUA/Sp/A_tr_18A.v l.37-57 (            ) ---- *)
(* a boolean test true at every u16, by computation (USpTac.zforallb counts in Z: linear, where checkNA's Z.of_nat per
   step is quadratic) *)
Lemma check16A : forall f, USpTac.zforallb (Z.to_nat 65536) 0 f = true -> forall x, 0 <= x < 65536 -> f x = true.
Proof. intros f H x Hx. apply (USpTac.zforallb_spec _ 0 f H). rewrite Z2Nat.id by lia. lia. Qed.

(* register [n] holds arithmetic on a u16 [u] (0 <= u < 65536): make it wz (T u), by computation over the 65536
   values *)
Ltac reg16 n u T :=
  let w := getreg n in
  lazymatch w with
  | Z_to_bv 64 ?e =>
      let f := eval pattern u in e in
      lazymatch f with ?g _ =>
        let MD := fresh "MD" in
        assert (MD : Z_to_bv 64 e = Z_to_bv 64 (T u))
          by (apply Z_to_bv_eqm; apply Z.eqb_eq;
              apply (check16A (fun x => g x mod 2^64 =? T x mod 2^64)); [vm_compute; reflexivity| lia]);
        cbv beta in MD; rewrite MD; clear MD
      end
  end.
Ltac md_reg16 n u k := reg16 n u (fun x : Z => x mod k).
(* ---- VERBATIM from DUA/Sp/A_tr_18A.v l.103-115 (            ) ---- *)
(** a cap as dsl.c stores it: 0 for a refused / absent buffer (U_tr_H18.cap_if) *)
Definition cap_ifA (p cap : Z) : Z := if p =? 0 then 0 else cap.

(** clang's (p == 0 ? 0 : cap) through seqz / addi -1 / and, as the stepper renders it (U_tr_H18.cap_expr_eq, no sext) *)
Lemma cap_exprA : forall p c, 0 <= p < 2^64 -> 0 <= c < 2^64 ->
  Z.land ((Z.b2z (p <? 1) + -1) mod 18446744073709551616) c = cap_ifA p c.
Proof.
  intros p c Hp Hc. unfold cap_ifA.
  destruct (Z.eqb_spec p 0) as [->|NE]; [reflexivity|].
  replace ((Z.b2z (p <? 1) + -1) mod 18446744073709551616) with (Z.ones 64)
    by (replace (p <? 1) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
  rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
Qed.
(* ---- VERBATIM from DUA/Sp/A9_seg2A.v l.24-32 (            ) ---- *)
(** [lw] of a C4 cell holding a u32 of 2^31 or more: the sign-extended word, as a non-negative literal *)
Lemma sx32_hiA : forall e, 2^31 <= e < 2^32 -> sx32 (Z_to_bv 64 e) = Z_to_bv 64 (e + (2^64 - 2^32)).
Proof.
  intros e He. unfold sx32. apply Z_to_bv_eqm. rewrite unsigned_lit_wrap.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64)%Z with 18446744073709551616%Z. change (2^32)%Z with 4294967296%Z in *. change (2^31)%Z with 2147483648%Z in *.
  Z.div_mod_to_equations. nia.
Qed.
(* ---- VERBATIM from DUA/Sp/A9_seg2A.v l.74-87 (            ) ---- *)
  (** the word [lw] loads from a C4 cell holding a u32: sign-extended *)
  Definition lw32A (p : Z) : Z := if p <? 2^31 then p else p + (2^64 - 2^32).

  Lemma sx32_lwA : forall p, 0 <= p < 2^32 -> sx32 (Z_to_bv 64 p) = Z_to_bv 64 (lw32A p).
  Proof.
    intros p R. unfold lw32A. destruct (Z.ltb_spec p (2^31)) as [L|L].
    - apply sx32_small. lia.
    - apply sx32_hiA. lia.
  Qed.

  Lemma lw32A_range : forall p, 0 <= p < 2^32 -> 0 <= lw32A p < 2^64 /\ lw32A p mod 2^32 = p.
  Proof.
    intros p R. unfold lw32A. destruct (Z.ltb_spec p (2^31)) as [L|L]; split; Z.div_mod_to_equations; lia.
  Qed.
(* ---- VERBATIM from DUA/Sp/A13_segA.v l.65-69 (            ) ---- *)
(** [snez] of a u64 as the stepper renders it *)
Lemma snez_u64A : forall r, 0 <= r -> Z.b2z (0 <? r) = if r =? 0 then 0 else 1.
Proof.
  intros r Hr. destruct (Z.eqb_spec r 0) as [->|NZ]; [reflexivity|]. rewrite (proj2 (Z.ltb_lt 0 r)) by lia. reflexivity.
Qed.

(* ===================================================================== *)
(* PART B: NEW, FOR THE ORIGINAL IMAGE (      ; in no patched text) *)
(* ===================================================================== *)
(* hi * 256 | lo = hi * 256 + lo for a byte lo (the two bytes of an inlined 16-bit read put together) *)
Lemma lor_shl8S : forall hi lo, 0 <= hi -> 0 <= lo < 256 -> Z.lor (hi * 256) lo = hi * 256 + lo.
Proof.
  intros hi lo Hh Hl. symmetry. change 256 with (2 ^ 8). rewrite <- Z.shiftl_mul_pow2 by lia.
  apply Z.add_nocarry_lor. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.ltb_spec n 8) as [L|G].
  - rewrite (Z.shiftl_spec_low hi 8 n) by lia. reflexivity.
  - assert (T : Z.testbit lo n = false)
      by (rewrite <- (Z.mod_small lo (2 ^ 8)) by lia; apply Z.mod_pow2_bits_high; lia).
    rewrite T. apply andb_false_r.
Qed.

(** the z_stream block of an inflate arm (112 bytes at pv) and its 14 shadow bytes, apart from each other and from
    target_run's real frame [S1, S1 + 704) (the patched A_tr_20A's zsblk20 is the same over dsl_step's 224-byte
    frame; this one is the ORIGINAL's, with the frame base as a parameter) *)
Definition zsblkS (S1 pv : Z) : Prop :=
  ((AddrA.img_hi <= pv /\ pv + 112 <= 0x7fff7000) \/ (0x10007fff8000 <= pv /\ pv + 112 <= 2 ^ 47))
  /\ (Z.shiftr pv 3 + SHB + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB)
  /\ (pv + 112 <= S1 \/ S1 + 704 <= pv)
  /\ (Z.shiftr pv 3 + SHB + 14 <= S1 \/ S1 + 704 <= Z.shiftr pv 3 + SHB).

(* modk_fix20 for a byte expression that is not directly under a word (e.g. followed by an add): the first
   [Z.land e 255] of the goal becomes bv_unsigned b mod k, by deciding all 256 cases *)
Ltac modk_fixS b BR k :=
  lazymatch goal with |- context [Z.land ?e 255] =>
    let EQ := fresh "EQK" in let bb := fresh "bb" in let Hb := fresh "Hb" in
    assert (EQ : Z.land e 255 = bv_unsigned b mod k)
      by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; symmetry; byte_eq20 bb Hb);
    rewrite EQ; clear EQ end.

(* ---- THE INLINED BYTE READ OF THE PROGRAM (dsl.c's dsl_u8, inlined at every use in the original image) ----
   THE READ's CODE, at every site (registers differ): position = [V + 16] ; end = [V + 32] ; position >= end -> the
   value is 0 ; else base = [V + 0] ; [V + 16] := position + 1 ; a = base + position ; the shadow byte of a behind
   `beqz` (the slow path: (a & 7) < that byte, else a report) ; the value = the byte at a.
   THE HYPOTHESES the tactics look for, BY TYPE (the lemma's premises; the names are the lemma's own):
     VAT psegs m vA v              u8ro psegs m (mv_prog v) P          mem_inv psegs m
     u8_pre vA v P                 0 < mv_prog_len v                   shz psegs m (mv_prog v) (mv_prog_len v)
     amem_rng vA VSIZE             amem_rng (mv_prog v) (mv_prog_len v)
     rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v)))
     optional: any other fact that names `Z.of_nat (nshz (mv_prog v) (mv_prog_len v))` (the program's shadow apart
               from a frame the segment stores into): rd_preS puts it in the same terms as the others.
   THE USE (V, PB, MI, K the lemma's names; MU, WM posed by the lemma):
     rd_preS vA v.  pose MU, WM.  vat_open V.  <the steps to the bounds branch>.
     destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
     - <the branch>.  rd_hitS v P.  rd_rwS v P K.      (* the 6 steps, the shadow facts, the lb ; b = the byte *)
       destruct (Z.eqb_spec ks 0) as [K0|KN].
       + subst ks. zstep. brF_t0 G. <the steps after the check>. eapply K; [vat_close; exact V| exact PB| exact MI|
           rd_shzS| exact MU| exact WM].
       + rd_slowS v ks. <the same steps>. <the same end>.
     - <the branch>. <the steps of the exhausted path>. rd_missS v P. rd_rwS v P K. <the same end>.
   What a read's continuation gets is what       's reader closes ask (A_inlrdS): VAT at the new record, mem_inv,
   munch inside V's cursor cell, wmono. Built sites: a19A_s2a / s2b / s2c (arm 19), a21A_s2a / s2c (arm 21). *)
(* the facts every read needs; the program's shadow run is named SPB / NB *)
Ltac rd_preS vA v :=
  lazymatch goal with
  | PRE : u8_pre vA v _, SZP : shz psegs _ (mv_prog v) (mv_prog_len v), RV : amem_rng vA VSIZE,
    RP : amem_rng (mv_prog v) (mv_prog_len v),
    FPS : rng _ (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) |- _ =>
    let WF := fresh "WF" in let AL := fresh "AL" in let VP := fresh "VP" in let VB := fresh "VB" in
    let PL := fresh "PL" in let PCFE := fresh "PCFE" in let FEPL := fresh "FEPL" in let PP := fresh "PP" in
    let SEP := fresh "SEP" in
    let Rpc := fresh "Rpc" in let Rpl := fresh "Rpl" in let Rpg := fresh "Rpg" in let Rfe := fresh "Rfe" in
    let VB47 := fresh "VB47" in let PB47 := fresh "PB47" in
    let r := fresh "r" in let LAST := fresh "LAST" in let SZU := fresh "SZU" in
    let NBv := fresh "NBv" in let HNS := fresh "HNS" in let SP0 := fresh "SP0" in let SVR := fresh "SVR" in
    let NB := fresh "NB" in let HNB := fresh "HNB" in let NBR := fresh "NBR" in
    let SPB := fresh "SPB" in let EPB := fresh "EPB" in
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP); unfold VSIZE in *;
    pose proof (wf_pc v WF) as Rpc; pose proof (wf_prog_len v WF) as Rpl;
    pose proof (wf_prog v WF) as Rpg; pose proof (wf_frame_end v WF) as Rfe; unfold zu64 in Rpc, Rpl, Rpg, Rfe;
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia);
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia);
    destruct SZP as (r & LAST & SZU); unfold shadow_of in SZU;
    assert (NBv : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))
                  = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)
      by (unfold shz_bytes, nshz; rewrite length_app, repeat_length; cbn [length];
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
    assert (HNS : Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) = Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)))
      by (rewrite NBv; unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          rewrite Z2Nat.id; [reflexivity|]; Z.div_mod_to_equations; lia);
    (* every hypothesis that names the run's length through nshz (FPS; a frame-separation fact, if the lemma has
       one) is put in the terms of the bytes' length; an equation (HNS itself) is left alone *)
    rewrite HNS in FPS;
    repeat match goal with
           | H : context [Z.of_nat (nshz (mv_prog v) (mv_prog_len v))] |- _ =>
               lazymatch type of H with
               | _ = _ => fail
               | _ => rewrite HNS in H
               end
           end;
    clear HNS; unfold shadow_of in FPS;
    assert (SP0 : 0 <= Z.shiftr (mv_prog v) 3 + SHB)
      by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
    assert (SVR : Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) <= vA
                  \/ vA + 648 <= Z.shiftr (mv_prog v) 3 + SHB)
      by (rewrite NBv; unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia);
    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *;
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity;
    clearbody NB;
    assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv; clear NBv;
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *;
    assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity;
    clearbody SPB
  end.

(* the program's shadow, given back to a continuation (the goal: shz psegs m' (mv_prog v) (mv_prog_len v)) *)
Ltac rd_shzS :=
  lazymatch goal with
  | LAST : shz_last_ok ?p ?l ?r, SZU : u8ro psegs _ ?SPB (shz_bytes ?p ?l ?r),
    EPB : id (?SPB = Z.shiftr ?p 3 + SHB) |- shz psegs _ ?p ?l =>
      exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
  end.

(* position < end (a fact of the context), after the bounds branch: base = [V + 0] ; add ; [V + 16] := position + 1 ;
   add ; srl 3 ; add the shadow base (6 steps) ; the shadow facts ; the lb of the shadow byte (1 step).
   Leaves: ks = the shadow byte with AOK (0, or 1 .. 7 with the address inside it), b = the program byte with
   EU : u8_val v P = zbyte_at P (mv_pc v), ZB : zbyte_at P (mv_pc v) = bv_unsigned b, EPC1 : u8_pc v = mv_pc v + 1,
   BR : 0 <= bv_unsigned b < 256, RB : the read fact of the byte itself *)
Ltac rd_hitS v P :=
  let EPC1 := fresh "EPC1" in let ks := fresh "ks" in let RDP := fresh "RDP" in let AOK := fresh "AOK" in
  let QS := fresh "QS" in let RDQ := fresh "RDQ" in let QSin := fresh "QSin" in let SZPc := fresh "SZPc" in
  let EU := fresh "EU" in let b := fresh "b" in let NB1 := fresh "NB1" in let ZB := fresh "ZB" in
  let RB := fresh "RB" in let BR := fresh "BR" in
  assert (EPC1 : u8_pc v = mv_pc v + 1)
    by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity);
  zstep; zstep; zstep; zstep; zstep; zstep;
  lazymatch goal with
  | LAST : shz_last_ok (mv_prog v) (mv_prog_len v) ?r,
    SZU : u8ro psegs _ ?SPB (shz_bytes (mv_prog v) (mv_prog_len v) ?r),
    EPB : id (?SPB = Z.shiftr (mv_prog v) 3 + SHB),
    NBR : id (?NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)
    |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SZPc : shz psegs mc (mv_prog v) (mv_prog_len v))
        by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]);
      destruct (shz_read psegs mc (mv_prog v) (mv_prog_len v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia) ltac:(lia)
                  SZPc ltac:(lia)) as (ks & RDP & AOK);
      unfold shadow_of in RDP; clear SZPc;
      set (QS := Z.shiftr (mv_prog v + mv_pc v) 3 + SHB) in *;
      lazymatch type of RDP with mrd ?s ?mm (wa ?a) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa a) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end;
      assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB)
        by (unfold QS; unfold id in EPB, NBR; rewrite EPB, NBR; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
            assert (mv_prog v / 8 <= (mv_prog v + mv_pc v) / 8) by (apply Z.div_le_mono; lia);
            assert ((mv_prog v + mv_pc v) / 8 <= (mv_prog v + mv_prog_len v - 1) / 8) by (apply Z.div_le_mono; lia);
            lia)
  end;
  zstep;
  assert (EU : u8_val v P = zbyte_at P (mv_pc v))
    by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity);
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB);
  lazymatch goal with
  | PB : u8ro psegs _ (mv_prog v) P |- _ =>
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB
  end;
  pose proof (bv_unsigned_in_range 8 b) as BR; unfold bv_modulus in BR; change (2 ^ Z.of_N 8) with 256 in BR.

(* the partial granule (ks <> 0 in the context): beqz not taken ; j ; and x,a,7 ; bge x,k (not taken) ; j back *)
Ltac rd_slowS v ks :=
  lazymatch goal with
  | AOK : addr_ok _ ks |- _ =>
      let KR := fresh "KR" in
      assert (KR : 1 <= ks <= 7) by (destruct AOK as [?|(? & ?)]; lia);
      rewrite (sxb_small ks) by lia;
      zstep; (let G := fresh "G" in (brF_f G; clear G));
      zstep; zstep; zstep;
      rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [?|(? & ?)]); lia);
      cbn [negb]; zstep
  end.

(* position >= end (a fact of the context): the value is 0 and V's record does not move *)
Ltac rd_missS v P :=
  let EU := fresh "EU" in let EPC := fresh "EPC" in
  assert (EU : u8_val v P = 0)
    by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity);
  assert (EPC : set_pc v (u8_pc v) = v)
    by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia);
        destruct v; reflexivity).

(* a continuation K, put in the terms the walk left: the byte b (after rd_hitS) or 0 and v itself (after rd_missS) *)
Ltac rd_rwS v P K :=
  repeat match goal with
         | E : u8_val v P = _ |- _ => rewrite E in K
         | E : u8_pc v = _ |- _ => rewrite E in K
         | E : zbyte_at P (mv_pc v) = _ |- _ => rewrite E in K
         | E : set_pc v (u8_pc v) = v |- _ => rewrite E in K
         end.

(* ---- r1: the flag of an EMPTY reservoir in the terms of the byte read. The contract gives `d_nbits d = 0` at an
   arm's entry and the compiler used it: several arms take a flag without testing the count (bits := the byte >> 1,
   count := 7, the flag = the byte & 1).       's flag close speaks flag_vmc / flag_val: these two lemmas join the
   two forms. NEW, in no patched text. ---- *)
Lemma flag_vmc_nb0S : forall v P, mv_nbits v = 0 ->
  flag_vmc v P = set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7.
Proof.
  intros v P E. unfold flag_vmc, flag_pc, flag_bits, flag_nbits. rewrite E. cbn [Z.eqb].
  rewrite <- (u8_pc_obyte v P), <- (u8_val_obyte v P). reflexivity.
Qed.
Lemma flag_val_nb0S : forall v P, mv_nbits v = 0 -> flag_val v P = Z.land (u8_val v P) 1.
Proof.
  intros v P E. unfold flag_val, flag_bits. rewrite E. cbn [Z.eqb]. rewrite <- (u8_val_obyte v P). reflexivity.
Qed.

(* ---- r2: (1) the window bits inflateInit2 / inflateReset2 get, by a base bs (a byte & 7) and m5 (a byte % 5): arms
   14 and 15 compute them by the same five-way branch (bs + 8 | - 8 - bs | bs + 24 | bs + 40 | 0). The patched texts
   state them through the model's ZArmsGen.iwb_of; an arm's top joins the two. NEW.
   (2) THE INLINED READ's WALK IN TWO HALVES, for a read whose address steps are not the usual six (arm 14's third
   read: the compiler fused it with the read before it: no reload of the position, another order):
     rd_hit0S v P.  <the site's own address steps, through the add of the shadow base>.  rd_hit1S v P.
   rd_hitS v P is rd_hit0S, six steps, rd_hit1S. ---- *)
Definition iwb5S (bs m5 : Z) : Z :=
  match m5 with 0 => bs + 8 | 1 => -8 - bs | 2 => bs + 24 | 3 => bs + 40 | _ => 0 end.

Ltac rd_hit0S v P :=
  let EPC1 := fresh "EPC1" in
  assert (EPC1 : u8_pc v = mv_pc v + 1)
    by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).

Ltac rd_hit1S v P :=
  let ks := fresh "ks" in let RDP := fresh "RDP" in let AOK := fresh "AOK" in
  let QS := fresh "QS" in let RDQ := fresh "RDQ" in let QSin := fresh "QSin" in let SZPc := fresh "SZPc" in
  let EU := fresh "EU" in let b := fresh "b" in let NB1 := fresh "NB1" in let ZB := fresh "ZB" in
  let RB := fresh "RB" in let BR := fresh "BR" in
  lazymatch goal with
  | LAST : shz_last_ok (mv_prog v) (mv_prog_len v) ?r,
    SZU : u8ro psegs _ ?SPB (shz_bytes (mv_prog v) (mv_prog_len v) ?r),
    EPB : id (?SPB = Z.shiftr (mv_prog v) 3 + SHB),
    NBR : id (?NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)
    |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SZPc : shz psegs mc (mv_prog v) (mv_prog_len v))
        by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]);
      destruct (shz_read psegs mc (mv_prog v) (mv_prog_len v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia) ltac:(lia)
                  SZPc ltac:(lia)) as (ks & RDP & AOK);
      unfold shadow_of in RDP; clear SZPc;
      set (QS := Z.shiftr (mv_prog v + mv_pc v) 3 + SHB) in *;
      lazymatch type of RDP with mrd ?s ?mm (wa ?a) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa a) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end;
      assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB)
        by (unfold QS; unfold id in EPB, NBR; rewrite EPB, NBR; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
            assert (mv_prog v / 8 <= (mv_prog v + mv_pc v) / 8) by (apply Z.div_le_mono; lia);
            assert ((mv_prog v + mv_pc v) / 8 <= (mv_prog v + mv_prog_len v - 1) / 8) by (apply Z.div_le_mono; lia);
            lia)
  end;
  zstep;
  assert (EU : u8_val v P = zbyte_at P (mv_pc v))
    by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity);
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB);
  lazymatch goal with
  | PB : u8ro psegs _ (mv_prog v) P |- _ =>
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB
  end;
  pose proof (bv_unsigned_in_range 8 b) as BR; unfold bv_modulus in BR; change (2 ^ Z.of_N 8) with 256 in BR.

(* ---- r3: a block of n bytes in LowMem or HighMem (a node of the inlined dsl_zalloc: 16 + its payload): its bounds,
   and the shadow byte of each of its addresses apart from it (the node's header stores come between its shadow
   loads). The general form of the 128-byte lemma three arm texts carried as a local copy (      's node_facts12,
   my node_facts14 / node_facts23). NEW. ---- *)
Lemma blk_factsS : forall B n, 0 < n -> amem_rng B n ->
  0 <= B /\ B + n <= 2 ^ 47
  /\ (forall x, B <= x < B + n ->
        0 <= Z.shiftr x 3 /\ (Z.shiftr x 3 + SHB + 1 <= B \/ B + n <= Z.shiftr x 3 + SHB)).
Proof.
  intros B n Hn H. unfold amem_rng, SHB, HIGHMEM_LO in *. change (2 ^ 47) with 140737488355328 in *.
  split; [destruct H as [H|H]; lia|]. split; [destruct H as [H|H]; lia|].
  intros x Hx. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  destruct H as [H|H]; Z.div_mod_to_equations; lia.
Qed.

(* ---- r4: (1) a word cell seen as its eight bytes: the contract's frame (ArmStmtA aflo_cells) holds every scratch
   word as `C8 w`; a segment whose premise is the byte form `[CB 8 j]` (a word it only overwrites) is met by this
   lemma at j := le8 w. (2) the word of a value reduced mod 2^64 is the word of the value (the board,        (3):
   image-free word arithmetic lives here). NEW. ---- *)
Lemma c8_cb8S : forall segs m A (w : word), rw_cells segs m A [C8 w] -> rw_cells segs m A [CB 8 (le8 w)].
Proof.
  intros segs m A w H. eapply InitMem.rw_cells_recast; [exact H| | |].
  - cbn. repeat split; try reflexivity; try (unfold le8, word_to_le_bytes; apply length_Z_to_le_bytes).
  - cbn [cells_bytes cbytes app]. reflexivity.
  - reflexivity.
Qed.

Lemma wz_modS : forall x, Z_to_bv 64 (x mod 2 ^ 64) = Z_to_bv 64 x.
Proof. intros x. apply Z_to_bv_eqm. apply Z.mod_mod. lia. Qed.

(* ---- r6: THE ONE PIECE OF THIS TEXT THAT WALKS THE IMAGE (the board's        of        (C); from       's
   `dcA_malj`,                                   7349ce4d l.318-335, its words but the name and the place of F / fc):
                        ([a1115]) is ONE jump to the interceptor's trampoline, [a1115] (= Orig/AsanW/ABase.AMALLOC_SYM,
   the entry AMalloc_iface.AI_malloc is stated at): every register as it comes. Every inlined dsl_zalloc site of
   the original takes this step after its `jal                     `. ---- *)
Section MalJmpS.
  Context {rc : runConstT}.
  Lemma aef_malloc_jmpS : forall (F : bvmap 5 word) (fc : bv 32)
      (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrA.f___interceptor_trampoline_malloc) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K.
    (* j __interceptor_trampoline_malloc *)
    zstep. exact K.
  Qed.
End MalJmpS.

(* ---- r7: V's TWO RESERVOIR CELLS (bits at V + 576, count at V + 580: two 4-byte cells of V's record) UNDER ONE
   8-BYTE STORE. Where an arm's reads see an exhausted program the compiler stores both words at once
   (`sd a0,576(s11)`, arm 14: a0 = 7 << 32); the stepper wants ONE cell for a store. So: before the step V's record
   is put in the form with one 8-byte cell there (vat_bits_joinS); after it, the record with the two words the
   stored word holds is given back (vat_bits_splitS; its byte equation is closed by le_bytes_eqS for a literal
   word: after vm_compute the two byte lists differ only in the bytes' proof fields). THE USE (V : VAT psegs m vA v, WF : vmc_wf v):
     pose proof (vat_bits_joinS psegs m vA v WF V) as V8. clear V. unfold vcells_lo in V8. cbn [app] in V8.
     <the steps, the 8-byte store among them>
     refine (vat_bits_splitS psegs _ vA v _ b n WF _ V8); le_bytes_eqS.   (* the goal: VAT .. (set_bits v b n) *)
   NEW, image-free. ---- *)
Ltac le_bytes_eqS := vm_compute; repeat (apply f_equal2; [apply bv_eq; reflexivity|]); reflexivity.

Lemma vat_bits_joinS : forall segs (m : mem) vA v, vmc_wf v -> VAT segs m vA v ->
  rw_cells segs m vA (vcells_lo v ++ [CB 384 (hbytes (mv_h v));
                                      CB 8 (le4 (Z_to_bv 64 (mv_bits v)) ++ le4 (Z_to_bv 64 (mv_nbits v)));
                                      CB 64 (mv_scratch v)]).
Proof.
  intros segs m vA v WF H. unfold VAT in H.
  eapply InitMem.rw_cells_recast; [exact H| | | reflexivity].
  - apply cells_wf_app. split; [cbn; tauto|]. cbn [cells_wf cell_wf].
    split; [rewrite hbytes_length, (wf_h_len v WF); reflexivity|].
    split; [rewrite length_app;
            first [rewrite !length_le4 | (unfold le4, word_to_le_bytes; rewrite !length_Z_to_le_bytes)]; reflexivity|].
    split; [exact (wf_scratch v WF)| exact I].
  - unfold vcells, vcells_hi. rewrite !cells_bytes_app.
    apply (f_equal (fun t => cells_bytes (vcells_lo v) ++ t)).
    first [reflexivity | (cbn [cells_bytes cbytes]; rewrite <- ?app_assoc; reflexivity)].
Qed.

Lemma vat_bits_splitS : forall segs (m : mem) vA v (w : word) b n, vmc_wf v ->
  le8 w = le4 (Z_to_bv 64 b) ++ le4 (Z_to_bv 64 n) ->
  rw_cells segs m vA (vcells_lo v ++ [CB 384 (hbytes (mv_h v)); C8 w; CB 64 (mv_scratch v)]) ->
  VAT segs m vA (set_bits v b n).
Proof.
  intros segs m vA v w b n WF E H. unfold VAT.
  eapply InitMem.rw_cells_recast; [exact H| apply vcells_wf; [exact (wf_h_len v WF)| exact (wf_scratch v WF)]| | reflexivity].
  change (vcells (set_bits v b n))
    with (vcells_lo v ++ [CB 384 (hbytes (mv_h v)); C4 (Z_to_bv 64 b); C4 (Z_to_bv 64 n); CB 64 (mv_scratch v)]).
  rewrite !cells_bytes_app. apply (f_equal (fun t => cells_bytes (vcells_lo v) ++ t)).
  cbn [cells_bytes cbytes]. rewrite E, <- ?app_assoc. reflexivity.
Qed.

(* ---- r8 (      ,           ;       's ask through the lead): TWO IMAGE-FREE HELPERS OF ARM 27, byte ranges of the
   patched DUA/Sp/A27_segA.v ca1b07c6 l.62-70 and l.72-86 under KIT NAMES: `remu_lit27` reads `remu_litS` here (remu
   on literal words), `a6_eq27` reads `a6_eqS` (the stepper's rendering of (snez(mode - 2) - 1) & s5).       's
   A27_pcA carries them as marked local copies until this edition stands. ---- *)
(* ---- VERBATIM from DUA/Sp/A27_segA.v l.62-71 (            ) ---- *)
(** remu on literal words (A_stgF2A.remu_litS, restated) *)
Lemma remu_litS : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
  mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
  apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

(* ---- VERBATIM from DUA/Sp/A27_segA.v l.72-86 (            ) ---- *)
(** the note's len argument: a6 = (snez(mode - 2) - 1) & s5, as the stepper renders it *)
Lemma a6_eqS : forall mode s5v, 0 <= mode <= 2 -> 0 <= s5v < 2^64 ->
  Z.land ((Z.b2z (0 <? (mode + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) s5v
  = (if mode =? 2 then s5v else 0).
Proof.
  intros mode s5v M S. assert (MC : mode = 0 \/ mode = 1 \/ mode = 2) by lia.
  destruct MC as [-> | [-> | ->]].
  - replace ((Z.b2z (0 <? (0 + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) with 0 by reflexivity.
    rewrite Z.land_0_l. reflexivity.
  - replace ((Z.b2z (0 <? (1 + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) with 0 by reflexivity.
    rewrite Z.land_0_l. reflexivity.
  - replace ((Z.b2z (0 <? (2 + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) with (Z.ones 64)
      by reflexivity.
    rewrite Z.land_comm, Z.land_ones by lia. exact (Z.mod_small s5v (2 ^ 64) S).
Qed.

(* r9: FROM THE PATCHED Both/DUA/Sp/A_tr_IA.v l.45-58 (image-free; U_u8 by its Orig path), VERBATIM: the brute-force
   check of a byte identity (U_tr_I's); the cursor after one byte; set_pc at the pc is the identity *)
Fixpoint checkNA (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNA k' f end.
Lemma checkNA_sound : forall k f, checkNA k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNA] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.

Definition i1_vA (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc v).

Lemma set_pc_idIA : forall v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_pc v) = v.
Proof. intros []. reflexivity. Qed.

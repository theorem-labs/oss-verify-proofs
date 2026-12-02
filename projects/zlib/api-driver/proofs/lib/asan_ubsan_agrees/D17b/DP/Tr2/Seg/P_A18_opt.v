(*                     (api r2          PLAIN, lps         ): ARM 18 (OP_INF_HEADER) on r2, the machine pieces of THE THREE
   BUFFERS: em = u16 #1 % 257, nm = u16 #2 % 129, cm = u16 #3 % 129 (clang's mulhu by the rodata words a_target_run_62 /
   a_target_run_86), and for each nonzero one an inlined dsl_zalloc(n) (live-cap test against 4 MiB, malloc(n + 16), memset,
   the chain link).                 11-15 text                            (              ) with the r2 offsets and registers:
     +0x2b60 auipc ; ld a2 = C257 ; or a1,a4,a1 ; mulhu ; sll 8 ; or ; sub s4 (em) ; beqz s4 ; add s2,s4,16 ;
             add a0,a0,s2 ; lui a1,0x400 ; bgeu a1,a0 -> +0x31b4 ; [+0x2b90 li a3,0 ; j +0x37b8] ;
             +0x31b4 mv s5,s3 ; mv a0,s2 ; jal malloc                                                     (oih_s4)
     +0x31c0 beqz a0 -> +0x37b0 (li a3,0) ; mv s3,a0 ; li a1,0 ; mv a2,s2 ; jal memset ; the link ; add a3,s3,16 ;
             j +0x37b4 ; +0x37b4 mv s3,s5                                                                 (oih_s5)
     +0x37b8 auipc ; ld s5 = C129 ; or a0,s10,s8 ; mulhu ; sll 7 ; sub ; sub s8 (nm) ; beqz s8 ; ld a0,704(sp) ;
             add s2,s8,16 ; add a0,a0,s2 ; lui a1,0x400 ; bgeu a1,a0 -> +0x37f4 ; [+0x37ec li s10,0 ; j +0x3850] (oih_s6)
     +0x37f4 sd s6,64(sp) ; sd a3,72(sp) ; mv s6,s3 ; mv a0,s2 ; jal malloc                             (oih_s7)
     +0x3808 beqz a0 -> +0x3840 (li s10,0) ; mv s3,a0 ; .. memset ; the link ; add s10,s3,16 ; j +0x3844 ;
             +0x3844 mv s3,s6 ; ld a3,72(sp) ; ld s6,64(sp)                                                (oih_s8)
     +0x3850 or a0,s11,s6 ; mulhu (s5 = C129 still) ; sll 7 ; sub ; sub s5 (cm) ; sd s3,264(sp) (the op spill) ;
             beqz s5 ; ld a0,704(sp) ; add s2,s5,16 ; add a0,a0,s2 ; lui a1,0x400 ; bgeu a1,a0 -> +0x3888 ;
             [+0x3880 li s6,0 ; j +0x38d4] ; +0x3888 mv s11,a3 ; mv a0,s2 ; jal malloc                     (oih_s9)
     +0x3894 beqz a0 -> +0x38cc (li s6,0) ; mv s3,a0 ; .. memset ; the link ; add s6,s3,16 ; j +0x38d0 ;
             +0x38d0 mv a3,s11 ; on to +0x38d4                                                           (oih_s10)
   r2 changes against 11-15: em in s4 (11-15: s3), the sizes in s2 (11-15: s1), the blocks in s3 (11-15: s2), the op s3
   kept in s5 / s6 across the first two grants and spilled to sp + 264 at +0x3864 (11-15: sp + 288 earlier), the extra
   buffer spilled to sp + 72 across the name grant (11-15: in s6), the s6 spill at sp + 64 (11-15: sp + 88), the cap tests
   as bgeu (taken = granted).
   THE MODS are checked on all 65536 u16 values by one vm_compute each (modIH), whatever the form zstep leaves.
   RAW MACHINE LEVEL: no model, no invariant, no Section. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A18_head P_A18_grant.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac brtIHo := let B := fresh "BR" in br_t B; clear B.
Ltac brfIHo := let B := fresh "BR" in br_f B; clear B.

(** the rodata word a_target_run_86 (bytes 02 7f c0 1f f0 07 fc 01), which stays in s5 from +0x37b8 to +0x3850 *)
Definition P_IH_C129V : Z := 142998016075267842.   (* a data word (the multiplier (2^64 + 2) / 129), not an address *)

(** a test on all values below n *)
Fixpoint allbIH (f : Z -> bool) (n : nat) : bool :=
  match n with O => true | S k => f (Z.of_nat k) && allbIH f k end.

Lemma allbIH_ok : forall f n, allbIH f n = true -> forall x, 0 <= x < Z.of_nat n -> f x = true.
Proof.
  intros f n. induction n as [|k IH]; intros H x Hx.
  - cbn in Hx. lia.
  - cbn [allbIH] in H. apply andb_prop in H. destruct H as [H1 H2].
    destruct (Z.eq_dec x (Z.of_nat k)) as [E|E].
    + subst x. exact H1.
    + apply IH; [exact H2| lia].
Qed.

(** a test on all byte pairs (the low and the high byte of a u16) *)
Lemma bytes2_casesIH : forall f : Z -> Z -> bool,
  allbIH (fun b => allbIH (fun a => f a b) 256) 256 = true ->
  forall a b, 0 <= a < 256 -> 0 <= b < 256 -> f a b = true.
Proof.
  intros f H a b Ha Hb.
  assert (H1 : allbIH (fun a0 => f a0 b) 256 = true).
  { exact (allbIH_ok (fun b0 => allbIH (fun a0 => f a0 b0) 256) 256 H b ltac:(change (Z.of_nat 256) with 256; lia)). }
  exact (allbIH_ok (fun a0 => f a0 b) 256 H1 a ltac:(change (Z.of_nat 256) with 256; lia)).
Qed.

(** r2 (        ): the two mods by ALGEBRA, not by the 11-15 65536-case vm check (that check was one 5 s sentence;
       's size gate). [x = l + 256 h < 2^16]; clang's mulhu by C257 = (2^64 + 256) / 257 and C129 = (2^64 + 2) / 129
    gives [x / 257] and [x / 129] exactly; the register forms are the ones zstep leaves (      A18Probe3). *)
Lemma mulhu_div_IH : forall x C d e, 0 <= x < 65536 -> 0 < d -> d * C = 2^64 + e -> 0 <= e -> e * (65536 / d) + (d - 1) * C < 2^64 ->
  Z.shiftr (x * C) 64 = x / d.
Proof.
  intros x C d e X D DC E B. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_mod x d ltac:(lia)) as DM. pose proof (Z.mod_pos_bound x d D) as MB.
  assert (QB : 0 <= x / d <= 65536 / d) by (split; [apply Z.div_pos; lia| apply Z.div_le_mono; lia]).
  assert (CP : 0 < C) by nia.
  symmetry. apply Z.div_unique with (r := e * (x / d) + C * (x mod d)).
  - left. split; [nia|].
    assert (B1 : e * (x / d) <= e * (65536 / d)) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (B2 : C * (x mod d) <= C * (d - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
    replace (C * (d - 1)) with ((d - 1) * C) in B2 by ring. lia.
  - rewrite DM at 1.
    replace ((d * (x / d) + x mod d) * C) with ((x / d) * (d * C) + C * (x mod d)) by ring.
    rewrite DC. ring.
Qed.

Lemma lor_mul256_IH : forall l h, 0 <= l < 256 -> 0 <= h -> Z.lor (256 * h) l = l + 256 * h.
Proof. intros l h L H. rewrite (Z.mul_comm 256 h). rewrite lor_bytes by lia. lia. Qed.

Lemma mod257_IH : forall l h, 0 <= l < 256 -> 0 <= h < 256 ->
  Z.lor (256 * h) l + - Z.lor (Z.land (Z.shiftl (Z.land (Z.shiftr (Z.lor (256 * h) l * 71777214294589696) 64) 18446744073709551615) 8)
                                  18446744073709551615)
                       (Z.land (Z.shiftr (Z.lor (256 * h) l * 71777214294589696) 64) 18446744073709551615)
  = (l + 256 * h) mod 257.
Proof.
  intros l h L H. rewrite lor_mul256_IH by lia.
  rewrite (mulhu_div_IH (l + 256 * h) 71777214294589696 257 256) by lia.
  pose proof (Z.div_mod (l + 256 * h) 257 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound (l + 256 * h) 257 ltac:(lia)) as MB.
  assert (QB : 0 <= (l + 256 * h) / 257 < 256) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite (land_ones64_IH ((l + 256 * h) / 257)) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. rewrite land_ones64_IH by lia.
  rewrite lor_bytes by lia. lia.
Qed.

Lemma mod129_IH : forall l h, 0 <= l < 256 -> 0 <= h < 256 ->
  Z.lor (256 * h) l + - Z.land (Z.shiftr (Z.lor (256 * h) l * 142998016075267842) 64) 18446744073709551615
  + - Z.land (Z.shiftl (Z.land (Z.shiftr (Z.lor (256 * h) l * 142998016075267842) 64) 18446744073709551615) 7) 18446744073709551615
  = (l + 256 * h) mod 129.
Proof.
  intros l h L H. rewrite lor_mul256_IH by lia.
  rewrite (mulhu_div_IH (l + 256 * h) 142998016075267842 129 2) by lia.
  pose proof (Z.div_mod (l + 256 * h) 129 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound (l + 256 * h) 129 ltac:(lia)) as MB.
  assert (QB : 0 <= (l + 256 * h) / 129 < 512) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite (land_ones64_IH ((l + 256 * h) / 129)) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 7) with 128. rewrite land_ones64_IH by lia. lia.
Qed.

(** the 11-15 check (kept for reference; not used on r2): the register value zstep leaves for clang's [(l + 256 h) % d],
    whatever its form, rewritten to the mod: the one [Z_to_bv 64 e] of the goal that is a function of [l] and [h] alone
    and agrees with the mod on all 65536 pairs *)
Ltac modIH l h d :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    let Fe := eval pattern l, h in e in
    lazymatch Fe with ?f _ _ =>
      let E := fresh "EM" in
      pose proof (bytes2_casesIH (fun a b => Z.eqb (f a b) ((a + 256 * b) mod d)) ltac:(vm_compute; reflexivity)
                    l h ltac:(lia) ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

(** +0x2b60: em := (l0 + 256 h0) % 257 into s4 ; the extra buffer's grant test ; s5 := s3 ; malloc(em + 16). a0 holds
    the live count [lv] (the header's grant left it there). *)
Lemma oih_s4 : forall (Q : machine_state -> Prop) (SP lv l0 h0 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m ->
  0 <= lv <= 4194304 -> 0 <= l0 < 256 -> 0 <= h0 < 256 ->
  (* exit S: no extra buffer (em = 0, or the cap refuses): a3 = 0 *)
  (forall (y10 y11 y12 y18 : word),
     (l0 + 256 * h0) mod 257 = 0 \/ 4194304 < lv + ((l0 + 256 * h0) mod 257 + 16) ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 (Z_to_bv 64 0) (Z_to_bv 64 (256 * h0)) x15 x16 x17
                      y18 x19 (Z_to_bv 64 ((l0 + 256 * h0) mod 257)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IH_MOD1) fc None m (seg_rom psegs))) ->
  (* exit M: at malloc's entry with a0 = s2 = em + 16, s5 = the op *)
  (forall (y11 y12 y13 : word),
     (l0 + 256 * h0) mod 257 <> 0 -> lv + ((l0 + 256 * h0) mod 257 + 16) <= 4194304 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MAL1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ((l0 + 256 * h0) mod 257 + 16))
                      y11 y12 y13 (Z_to_bv 64 (256 * h0)) x15 x16 x17
                      (Z_to_bv 64 ((l0 + 256 * h0) mod 257 + 16)) x19 (Z_to_bv 64 ((l0 + 256 * h0) mod 257)) x19 x22 x23 x24 x25 x26 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 lv) (Z_to_bv 64 l0) x12 x13 (Z_to_bv 64 (256 * h0)) x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_MOD0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI LV L0 H0 KS KM.
  unfold P_IH_MOD0, P_IH_MOD1, P_IH_RET_MAL1 in *.
  (* auipc a2 ; ld a2 = C257 ; or a1,a4,a1 ; mulhu a2,a1,a2 ; sll a3,a2,8 ; or a2,a3,a2 ; sub s4,a1,a2 *)
  do 7 zstep.
  rewrite (mod257_IH l0 h0) by lia.
  pose proof (Z.mod_pos_bound (l0 + 256 * h0) 257 ltac:(lia)) as EMR.
  remember ((l0 + 256 * h0) mod 257) as em eqn:EEM.
  (* beqz s4 *)
  zstep.
  destruct (Z.eq_dec em 0) as [E0|EN0].
  { brtIHo. (* +0x2b90: li a3,0 ; j +0x37b8 *) zstep. zstep. eapply KS. left. exact E0. }
  brfIHo.
  (* add s2,s4,16 ; add a0,a0,s2 ; lui a1,0x400 ; bgeu a1,a0 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases 4194304 (lv + (em + 16))) as [C2|C2].
  { brfIHo. (* +0x2b90: li a3,0 ; j +0x37b8 *) zstep. zstep. eapply KS. right. exact C2. }
  brtIHo.
  (* +0x31b4: mv s5,s3 ; mv a0,s2 ; jal tramp_alloc_raw_malloc *)
  zstep. zstep. zstep.
  eapply KM; [exact EN0| exact C2].
Qed.

(** +0x31c0: back from the extra buffer's malloc (a0 = the block A of n + 16 bytes, or 0): the NULL test (a3 := 0) ;
    memset(A, 0, n + 16) ; the chain link ; a3 := A + 16 (the buffer) ; s3 := s5 (the op back) ; on to +0x37b8 *)
Lemma oih_s5 : forall (Q : machine_state -> Prop) (SP n A : Z) (v : vmc) (junk : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= A < 2^64 -> 0 <= n <= 65536 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  (A <> 0 -> rw_cells psegs m A [CB (Z.to_nat (n + 16)) junk] /\ A + (n + 16) <= SP) ->
  (* exit G: no grant: a3 = 0, s3 = s5 *)
  (A = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MAL1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12
                      (Z_to_bv 64 0) x14 x15 x16 x17 (Z_to_bv 64 (n + 16)) x21 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IH_MOD1) fc None m (seg_rom psegs))) ->
  (* exit H: the buffer A + 16 in a3, s3 = s5 *)
  (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word), A <> 0 ->
     VAT psegs m' (SP + 520) (set_arena v A (mv_live v + (n + 16))) ->
     rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (n + 16)); CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
     munch [(A, A + (n + 16)); (SP + 520 + 176, SP + 520 + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MS1) (Z_to_bv 64 SP) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 (Z_to_bv 64 (A + 16))
                      y14 y15 y16 y17 (Z_to_bv 64 (n + 16)) x21 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 P_IH_MOD1) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MAL1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13
                   x14 x15 x16 x17 (Z_to_bv 64 (n + 16)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_RET_MAL1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB AR NR V WF MI BLK KG KH.
  unfold P_IH_RET_MAL1, P_IH_RET_MS1, P_IH_MOD1, P_MEMSET in *.
  pose proof (wf_live v WF) as RL. pose proof (wf_arena v WF) as RA. unfold zu64 in RL, RA.
  (* beqz a0 *)
  zstep.
  destruct (Z.eq_dec A 0) as [AZ|ANZ].
  { subst A. brtIHo. (* +0x37b0: li a3,0 ; mv s3,s5 *) zstep. zstep. apply KG. reflexivity. }
  brfIHo.
  destruct (BLK ANZ) as [BK ASP]. clear BLK.
  pose proof (munch_refl [(A, A + (n + 16)); (SP + 520 + 176, SP + 520 + 192)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s3,a0 ; li a1,0 ; mv a2,s2 ; jal memset *)
  zstep. zstep. zstep. zstep.
  vat_open V.
  call (memset_specZ A 0 (n + 16)); [lia| lia| lia| lia| exact BK| exact MI|].
  rename MI0 into MI.
  change (0 mod 256) with 0 in POST.
  rewrite (Z.add_comm n 16) in POST.
  pose proof (zero_block_splitIH _ A n ltac:(lia) POST) as [BH BP]. clear POST.
  (* ld a0,696(sp) ; sd s2,8(s3) ; sd a0,0(s3) ; ld a0,704(sp) ; add a0,a0,s2 ; sd s3,696(sp) ; sd a0,704(sp) ;
     add a3,s3,16 ; j +0x37b4 ; mv s3,s5 *)
  do 10 zstep.
  eapply KH; [exact ANZ| unfold set_arena; vat_close; exact V| | exact MU| exact WM| exact MI].
  apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (n + 16))]
                  [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
  split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia.
  first [exact BP| assumption].
Qed.

(** +0x37b8: nm := (l1 + 256 h1) % 129 into s8 (s5 := the rodata word C129, kept) ; the name buffer's grant test *)
Lemma oih_s6 : forall (Q : machine_state -> Prop) (SP l1 h1 : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> mv_live v <= 4194304 ->
  0 <= l1 < 256 -> 0 <= h1 < 256 ->
  (* exit S: no name buffer: s10 = 0, on to +0x3850 *)
  (forall (y10 y11 y12 y18 : word),
     (l1 + 256 * h1) mod 129 = 0 \/ 4194304 < mv_live v + ((l1 + 256 * h1) mod 129 + 16) ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      y18 x19 x20 (Z_to_bv 64 P_IH_C129V) x22 x23 (Z_to_bv 64 ((l1 + 256 * h1) mod 129)) x25 (Z_to_bv 64 0) x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 P_IH_MOD2) fc None m (seg_rom psegs))) ->
  (* exit A: the name buffer's grant at +0x37f4 with s2 = nm + 16 *)
  (forall (y10 y11 y12 : word),
     (l1 + 256 * h1) mod 129 <> 0 -> mv_live v + ((l1 + 256 * h1) mod 129 + 16) <= 4194304 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 ((l1 + 256 * h1) mod 129 + 16)) x19 x20 (Z_to_bv 64 P_IH_C129V) x22 x23
                      (Z_to_bv 64 ((l1 + 256 * h1) mod 129)) x25 (Z_to_bv 64 (256 * h1)) x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 P_IH_AL2) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 l1) x25 (Z_to_bv 64 (256 * h1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_MOD1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI V WF LIVE L1 H1 KS KA.
  unfold P_IH_MOD1, P_IH_MOD2, P_IH_AL2 in *.
  pose proof (wf_live v WF) as RL. unfold zu64 in RL.
  (* auipc a0 ; ld s5 = C129 ; or a0,s10,s8 ; mulhu a1,a0,s5 ; sll a2,a1,7 ; sub a0,a0,a1 ; sub s8,a0,a2 *)
  do 7 zstep.
  rewrite (mod129_IH l1 h1) by lia.
  pose proof (Z.mod_pos_bound (l1 + 256 * h1) 129 ltac:(lia)) as NMR.
  remember ((l1 + 256 * h1) mod 129) as nm eqn:ENM.
  (* beqz s8 *)
  zstep.
  destruct (Z.eq_dec nm 0) as [E0|EN0].
  { brtIHo. (* +0x37ec: li s10,0 ; j +0x3850 *) zstep. zstep. eapply KS. left. exact E0. }
  brfIHo.
  (* ld a0,704(sp) ; add s2,s8,16 ; add a0,a0,s2 ; lui a1,0x400 ; bgeu a1,a0 *)
  vat_open V. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases 4194304 (mv_live v + (nm + 16))) as [C2|C2].
  { brfIHo. (* +0x37ec: li s10,0 ; j +0x3850 *) zstep. zstep. eapply KS. right. exact C2. }
  brtIHo.
  eapply KA; [exact EN0| exact C2].
Qed.

(** +0x37f4: the name buffer's grant: s6 (the low byte of u16 #3) spilled to sp + 64, a3 (the extra buffer) to sp + 72 ;
    s6 := s3 (the op) ; a0 := s2 ; the call of tramp_alloc_raw_malloc *)
Lemma oih_s7 : forall (Q : machine_state -> Prop) (SP pe nb : Z) (w64 w72 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pe < 2^64 -> 0 <= nb < 2^64 ->
  mem_inv psegs m -> rw_cells psegs m (SP + 64) [C8 w64; C8 w72] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 64) [C8 x22; C8 (Z_to_bv 64 pe)] -> munch [(SP + 64, SP + 80)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MAL2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 nb) x11 x12 (Z_to_bv 64 pe)
                      x14 x15 x16 x17 (Z_to_bv 64 nb) x19 x20 x21 x19 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_tramp_alloc_raw_malloc) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 pe) x14 x15 x16 x17
                   (Z_to_bv 64 nb) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_AL2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PER NBR MI W64 K. unfold P_IH_AL2, P_IH_RET_MAL2 in *.
  pose proof (munch_refl [(SP + 64, SP + 80)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd s6,64(sp) ; sd a3,72(sp) ; mv s6,s3 ; mv a0,s2 ; jal tramp_alloc_raw_malloc *)
  zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x3808: back from the name buffer's malloc (a0 = the block A of n + 16 bytes, or 0): the NULL test (s10 := 0) ;
    memset ; the chain link ; s10 := A + 16 ; then s3 := s6 (the op back) ; a3 := the spill at sp + 72 (the extra
    buffer) ; s6 := the spill at sp + 64 *)
Lemma oih_s8 : forall (Q : machine_state -> Prop) (SP n A pe : Z) (w64 : word) (v : vmc) (junk : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= A < 2^64 -> 0 <= n <= 65536 -> 0 <= pe < 2^64 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m -> rw_cells psegs m (SP + 64) [C8 w64; C8 (Z_to_bv 64 pe)] ->
  (A <> 0 -> rw_cells psegs m A [CB (Z.to_nat (n + 16)) junk] /\ A + (n + 16) <= SP) ->
  (* exit G: no grant: s10 = 0 *)
  (A = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MAL2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12
                      (Z_to_bv 64 pe) x14 x15 x16 x17 (Z_to_bv 64 (n + 16)) x22 x20 x21 w64 x23 x24 x25 (Z_to_bv 64 0) x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 P_IH_MOD2) fc None m (seg_rom psegs))) ->
  (* exit H: the buffer A + 16 in s10 *)
  (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word), A <> 0 ->
     VAT psegs m' (SP + 520) (set_arena v A (mv_live v + (n + 16))) ->
     rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (n + 16)); CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
     rw_cells psegs m' (SP + 64) [C8 w64; C8 (Z_to_bv 64 pe)] ->
     munch [(A, A + (n + 16)); (SP + 520 + 176, SP + 520 + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MS2) (Z_to_bv 64 SP) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 (Z_to_bv 64 pe)
                      y14 y15 y16 y17 (Z_to_bv 64 (n + 16)) x22 x20 x21 w64 x23 x24 x25 (Z_to_bv 64 (A + 16)) x27 y28 y29 y30 y31)
           F (Z_to_bv 64 P_IH_MOD2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MAL2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13
                   x14 x15 x16 x17 (Z_to_bv 64 (n + 16)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_RET_MAL2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB AR NR PER V WF MI W64 BLK KG KH.
  unfold P_IH_RET_MAL2, P_IH_RET_MS2, P_IH_MOD2, P_MEMSET in *.
  pose proof (wf_live v WF) as RL. pose proof (wf_arena v WF) as RA. unfold zu64 in RL, RA.
  (* beqz a0 *)
  zstep.
  destruct (Z.eq_dec A 0) as [AZ|ANZ].
  { subst A. brtIHo. (* +0x3840: li s10,0 ; mv s3,s6 ; ld a3,72(sp) ; ld s6,64(sp) *) zstep. zstep. zstep. zstep. apply KG. reflexivity. }
  brfIHo.
  destruct (BLK ANZ) as [BK ASP]. clear BLK.
  pose proof (munch_refl [(A, A + (n + 16)); (SP + 520 + 176, SP + 520 + 192)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s3,a0 ; li a1,0 ; mv a2,s2 ; jal memset *)
  zstep. zstep. zstep. zstep.
  vat_open V.
  call (memset_specZ A 0 (n + 16)); [lia| lia| lia| lia| exact BK| exact MI|].
  rename MI0 into MI.
  change (0 mod 256) with 0 in POST.
  rewrite (Z.add_comm n 16) in POST.
  pose proof (zero_block_splitIH _ A n ltac:(lia) POST) as [BH BP]. clear POST.
  (* ld a0,696(sp) ; sd s2,8(s3) ; sd a0,0(s3) ; ld a0,704(sp) ; add a0,a0,s2 ; sd s3,696(sp) ; sd a0,704(sp) ;
     add s10,s3,16 ; j +0x3844 ; mv s3,s6 ; ld a3,72(sp) ; ld s6,64(sp) *)
  do 12 zstep.
  eapply KH; [exact ANZ| unfold set_arena; vat_close; exact V| | eassumption| exact MU| exact WM| exact MI].
  apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (n + 16))]
                  [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
  split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia.
  first [exact BP| assumption].
Qed.

(** +0x3850: cm := (l2 + 256 h2) % 129 into s5 (C129 still in s5) ; the op s3 spilled to sp + 264 ; the comment
    buffer's grant test ; s11 := a3 (the extra buffer) ; malloc(cm + 16) *)
Lemma oih_s9 : forall (Q : machine_state -> Prop) (SP l2 h2 pe : Z) (w264 : word) (v : vmc) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> mv_live v <= 4194304 ->
  0 <= l2 < 256 -> 0 <= h2 < 256 -> 0 <= pe < 2^64 -> rw_cells psegs m (SP + 264) [C8 w264] ->
  (* exit S: no comment buffer: s6 = 0, on to +0x38d4 *)
  (forall (m' : word -> option byte) (y10 y11 y12 y18 : word),
     (l2 + 256 * h2) mod 129 = 0 \/ 4194304 < mv_live v + ((l2 + 256 * h2) mod 129 + 16) ->
     rw_cells psegs m' (SP + 264) [C8 x19] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     VAT psegs m' (SP + 520) v ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 (Z_to_bv 64 pe) x14 x15 x16 x17
                      y18 x19 x20 (Z_to_bv 64 ((l2 + 256 * h2) mod 129)) (Z_to_bv 64 0) x23 x24 x25 x26 (Z_to_bv 64 (256 * h2))
                      x28 x29 x30 x31)
           F (Z_to_bv 64 P_IH_FILL) fc None m' (seg_rom psegs))) ->
  (* exit M: at malloc's entry with a0 = s2 = cm + 16, s11 = the extra buffer *)
  (forall (m' : word -> option byte) (y11 y12 : word),
     (l2 + 256 * h2) mod 129 <> 0 -> mv_live v + ((l2 + 256 * h2) mod 129 + 16) <= 4194304 ->
     rw_cells psegs m' (SP + 264) [C8 x19] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     VAT psegs m' (SP + 520) v ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MAL3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ((l2 + 256 * h2) mod 129 + 16))
                      y11 y12 (Z_to_bv 64 pe) x14 x15 x16 x17
                      (Z_to_bv 64 ((l2 + 256 * h2) mod 129 + 16)) x19 x20 (Z_to_bv 64 ((l2 + 256 * h2) mod 129)) (Z_to_bv 64 l2)
                      x23 x24 x25 x26 (Z_to_bv 64 pe) x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_tramp_alloc_raw_malloc) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 pe) x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 P_IH_C129V) (Z_to_bv 64 l2) x23 x24 x25 x26 (Z_to_bv 64 (256 * h2)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_MOD2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI V WF LIVE L2 H2 PER W264 KS KM.
  unfold P_IH_MOD2, P_IH_FILL, P_IH_RET_MAL3, P_IH_C129V in *.
  pose proof (wf_live v WF) as RL. unfold zu64 in RL.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* or a0,s11,s6 ; mulhu a1,a0,s5 ; sll a2,a1,7 ; sub a0,a0,a1 ; sub s5,a0,a2 *)
  do 5 zstep.
  rewrite (mod129_IH l2 h2) by lia.
  pose proof (Z.mod_pos_bound (l2 + 256 * h2) 129 ltac:(lia)) as CMR.
  remember ((l2 + 256 * h2) mod 129) as cm eqn:ECM.
  (* sd s3,264(sp) *)
  zstep.
  (* beqz s5 *)
  zstep.
  destruct (Z.eq_dec cm 0) as [E0|EN0].
  { brtIHo. (* +0x3880: li s6,0 ; j +0x38d4 *) zstep. zstep.
    eapply KS; [left; exact E0| first [eassumption | (vat_close; eassumption)] ..]. }
  brfIHo.
  (* ld a0,704(sp) ; add s2,s5,16 ; add a0,a0,s2 ; lui a1,0x400 ; bgeu a1,a0 *)
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases 4194304 (mv_live v + (cm + 16))) as [C2|C2].
  { brfIHo. (* +0x3880: li s6,0 ; j +0x38d4 *) zstep. zstep.
    eapply KS; [right; exact C2| first [eassumption | (vat_close; eassumption)] ..]. }
  brtIHo.
  (* +0x3888: mv s11,a3 ; mv a0,s2 ; jal tramp_alloc_raw_malloc *)
  zstep. zstep. zstep.
  eapply KM; [exact EN0| exact C2| first [eassumption | (vat_close; eassumption)] ..].
Qed.

(** +0x3894: back from the comment buffer's malloc (a0 = the block A of n + 16 bytes, or 0): the NULL test (s6 := 0) ;
    memset ; the chain link ; s6 := A + 16 ; then a3 := s11 (the extra buffer back) ; on to +0x38d4 *)
Lemma oih_s10 : forall (Q : machine_state -> Prop) (SP n A pe : Z) (v : vmc) (junk : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= A < 2^64 -> 0 <= n <= 65536 -> 0 <= pe < 2^64 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  (A <> 0 -> rw_cells psegs m A [CB (Z.to_nat (n + 16)) junk] /\ A + (n + 16) <= SP) ->
  (* exit G: no grant: s6 = 0 *)
  (A = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MAL3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12
                      (Z_to_bv 64 pe) x14 x15 x16 x17 (Z_to_bv 64 (n + 16)) x19 x20 x21 (Z_to_bv 64 0) x23 x24 x25 x26 (Z_to_bv 64 pe)
                      x28 x29 x30 x31)
           F (Z_to_bv 64 P_IH_FILL) fc None m (seg_rom psegs))) ->
  (* exit H: the buffer A + 16 in s6, the block in s3 *)
  (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word), A <> 0 ->
     VAT psegs m' (SP + 520) (set_arena v A (mv_live v + (n + 16))) ->
     rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (n + 16)); CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
     munch [(A, A + (n + 16)); (SP + 520 + 176, SP + 520 + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MS3) (Z_to_bv 64 SP) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 (Z_to_bv 64 pe)
                      y14 y15 y16 y17 (Z_to_bv 64 (n + 16)) (Z_to_bv 64 A) x20 x21 (Z_to_bv 64 (A + 16)) x23 x24 x25 x26 (Z_to_bv 64 pe)
                      y28 y29 y30 y31)
           F (Z_to_bv 64 P_IH_FILL) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IH_RET_MAL3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13
                   x14 x15 x16 x17 (Z_to_bv 64 (n + 16)) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 pe) x28 x29 x30 x31)
        F (Z_to_bv 64 P_IH_RET_MAL3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB AR NR PER V WF MI BLK KG KH.
  unfold P_IH_RET_MAL3, P_IH_RET_MS3, P_IH_FILL, P_MEMSET in *.
  pose proof (wf_live v WF) as RL. pose proof (wf_arena v WF) as RA. unfold zu64 in RL, RA.
  (* beqz a0 *)
  zstep.
  destruct (Z.eq_dec A 0) as [AZ|ANZ].
  { subst A. brtIHo. (* +0x38cc: li s6,0 ; mv a3,s11 *) zstep. zstep. apply KG. reflexivity. }
  brfIHo.
  destruct (BLK ANZ) as [BK ASP]. clear BLK.
  pose proof (munch_refl [(A, A + (n + 16)); (SP + 520 + 176, SP + 520 + 192)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s3,a0 ; li a1,0 ; mv a2,s2 ; jal memset *)
  zstep. zstep. zstep. zstep.
  vat_open V.
  call (memset_specZ A 0 (n + 16)); [lia| lia| lia| lia| exact BK| exact MI|].
  rename MI0 into MI.
  change (0 mod 256) with 0 in POST.
  rewrite (Z.add_comm n 16) in POST.
  pose proof (zero_block_splitIH _ A n ltac:(lia) POST) as [BH BP]. clear POST.
  (* ld a0,696(sp) ; sd s2,8(s3) ; sd a0,0(s3) ; ld a0,704(sp) ; add a0,a0,s2 ; sd s3,696(sp) ; sd a0,704(sp) ;
     add s6,s3,16 ; j +0x38d0 ; mv a3,s11 *)
  do 10 zstep.
  eapply KH; [exact ANZ| unfold set_arena; vat_close; exact V| | exact MU| exact WM| exact MI].
  apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (n + 16))]
                  [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
  split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia.
  first [exact BP| assumption].
Qed.

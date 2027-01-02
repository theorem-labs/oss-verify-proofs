(*                      (api r2          PLAIN, pin            , lps         ): the machine pieces of ARM 23 (OP_INF_COPY) on r2,
   INLINED in target_run. Port of the 11-15 D17b/DP/Sp/P_icopyO_head.v (ic23_s0 .. ic23_s4) and D17b/DP/Sp/P_cpputO.v
   (cpput_s0 / cpput_s1 / cpfail_s) by symbol plus offset, over the r2 frame D17b/DP/Tr2/PSpFrame (V @520, hn @280, band A
   @80: ZCAP_80 @200, frame 1328). Read off the r2 plain pin (          dis/target_run.dis,             ):
     +0x10ac sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_inf                            (ic23_s0)
     +0x10bc li s11,2 ; bnez a0 (else j +0x3acc) ; mv s0,a0 ;
             ld a0,704(sp) ; lui a1,        ; ld a2,200(sp) ; add a0,a0,a2 ; addw a1,a1,-1 ; bgeu a0,a1 (else j +0x3acc) ;
             li a0,128 ; li s2,128 ; jal tramp_alloc_raw_malloc                                          (ic23_s1)
     +0x10f4 bnez a0 (else j +0x3acc) ; mv s1,a0 ; li a2,128 ; li a1,0 ; jal memset ;
             ld a0,696(sp) ; sd s2,8(s1) ; sd a0,0(s1) ; ld a0,704(sp) ; add a0,a0,128 ; sd s1,696(sp) ; sd a0,704(sp) ;
             add s1,s1,16 ; mv a0,s1 ; mv a1,s0 ; jal inflateCopy                                       (ic23_s2)
     +0x1138 mv s0,a0 ; a1 = the format "inf_copy rc=%d\n" ; add a0,sp,520 ; mv a2,s0 ; jal dsl_note   (ic23_s3)
     +0x1150 bnez s0 (to +0x1730) ; ld a3,280(sp) ; add a0,sp,520 ; li a1,4 ; mv a2,s1 ; jal dsl_hput  (ic23_s4)
     +0x1168 li s11,0 ; j +0x3acc                                                                    (ic23_s5 = 11-15 cpput_s1)
     +0x1730 li s11,1 ; j +0x3acc                                                                    (ic23_fail = 11-15 cpfail_s)
   r2 changes from 11-15: the offsets; the frame (V 536 -> 520, hn 296 -> 280, ZCAP_80 232 -> 200, frame 1344 -> 1328); the callee
   tramp_alloc_raw_malloc (11-15                     ); the put is INLINE after the note (11-15: the shared piece +0x1118 with arm 12,
   whose [mv a2,s1] is now ic23_s4's last-but-one instruction); every exit goes to the accounting tail P_ACCT = +0x3acc.
   RAW MACHINE LEVEL: no model, no invariant. memset by D17b/DP/F_memset.memset_spec (built in w2; the 11-15 wrapper
   P_libwrap.memset_specZ restated here as memset_specZ23, same proof). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_IC_ENTRY : Z := (addr! (AddrP.f_target_run + 0x10ac)).        (** = P_ARM_ENTRY 23 *)
Definition P_IC_RET_WI : Z := (addr! (AddrP.f_target_run + 0x10bc)).       (** ra of the jal want_inf *)
Definition P_IC_RET_MALLOC : Z := (addr! (AddrP.f_target_run + 0x10f4)).   (** ra of the jal tramp_alloc_raw_malloc *)
Definition P_IC_RET_COPY : Z := (addr! (AddrP.f_target_run + 0x1138)).     (** ra of the jal inflateCopy *)
Definition P_IC_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x1150)).     (** ra of the jal dsl_note *)
Definition P_IC_RET_HPUT : Z := (addr! (AddrP.f_target_run + 0x1168)).     (** ra of the jal dsl_hput *)
Definition P_IC_T1730 : Z := (addr! (AddrP.f_target_run + 0x1730)).        (** the LIBERR exit (li s11,1 ; j +0x3acc) *)
Definition P_MEMSET : Z := AddrP.f_memset.

Lemma P_IC_ENTRY_arm : P_IC_ENTRY = P_ARM_ENTRY 23.
Proof. vm_compute. reflexivity. Qed.

(** the 11-15 P_libwrap.memset_specZ (same statement, same proof), over the r2 F_memset *)
Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat len))].

Lemma memset_specZ23 : forall (dst c len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  0 <= dst < 2^64 -> 0 <= len < 2^64 -> dst + len <= 2^64 -> 0 <= c < 2^64 ->
  rw_cells psegs m dst [CB (Z.to_nat len) junk] -> mem_inv psegs m ->
  evt psegs (memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 P_MEMSET) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 L0 DL C0 DST MI.
  pose proof (memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

(** the fresh zeroed 128-byte block as two header words + the 112-byte payload (11-15 P_icopyO_head.zero_block_split112) *)
Lemma zero_block_split112 : forall m A,
  rw_cells psegs m A [CB 128 (repeat (Z_to_bv 8 0) 128)] ->
  rw_cells psegs m A [CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
  /\ rw_cells psegs m (A + 16) [CB 112 (repeat (Z_to_bv 8 0) 112)].
Proof.
  intros m A H0.
  assert (R : rw_cells psegs m A ([CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)] ++ [CB 112 (repeat (Z_to_bv 8 0) 112)])).
  { eapply rw_cells_recast; [exact H0| | |].
    - cbn. repeat split; reflexivity.
    - reflexivity.
    - reflexivity. }
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. replace (A + Z.of_nat 16) with (A + 16) in R2 by lia. exact R2.
Qed.

(** +0x10ac: hn := 0 ; want_inf(V, &hn) *)
Lemma ic23_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 280) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 0)] -> munch [(SP + 280, SP + 288)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IC_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 (SP + 280)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_want_inf) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IC_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold P_IC_ENTRY, P_IC_RET_WI in *.
  pose proof (munch_refl [(SP + 280, SP + 288)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x10bc: s11 := 2 ; the NULL test ; s0 := the source stream ; the live-cap compare of the inlined dsl_zalloc (128 = 112 + 16) ;
    a0 := 128 ; s2 := 128 ; the call of tramp_alloc_raw_malloc (to its entry) *)
Lemma ic23_s1 : forall (Q : machine_state -> Prop) (SP pv af rep : Z) (k : pconst) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> PCONSTS m SP k af rep -> mv_live v <= 4194304 ->
  (* exit N: want_inf gave NULL: the accounting tail with s11 = 2 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit R: the live cap refuses: the accounting tail with s11 = 2 *)
  (forall (y10 y11 y12 : word), pv <> 0 -> 4194304 < mv_live v + 128 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit M: at tramp_alloc_raw_malloc's entry with a0 = 128 *)
  (forall (y11 y12 : word), pv <> 0 -> mv_live v + 128 <= 4194304 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IC_RET_MALLOC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 128) y11 y12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 128) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IC_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR V WF BD LIVE KN KR KM.
  unfold P_IC_RET_WI, P_IC_RET_MALLOC, P_ACCT in *.
  destruct BD as [BD BP]. unfold const_cells, ZCAP_80, ZCAP_CMP, PDSL_STATICS, P_BAND_OFF in BD.
  pose proof (wf_live v WF) as RL. unfold zu64 in RL.
  (* li s11,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  { subst pv. br_f B0. clear B0. zstep. apply KN. reflexivity. }
  br_t B0. clear B0.
  (* mv s0,a0 ; ld a0,704(sp) ; lui a1 ; ld a2,200(sp) ; add ; addw ; bgeu *)
  vat_open V. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* the compare is on (live + ZCAP_80) mod 2^64 against ZCAP_CMP: taken <-> live + 128 <= 4 MiB *)
  if_cases B1; zify_cond B1; change 18446744073709551615 with (Z.ones 64) in B1; rewrite Z.land_ones in B1 by lia.
  - assert (C : mv_live v + 128 <= 4194304) by (clear -B1 RL LIVE; Z.div_mod_to_equations; lia).
    (* li a0,128 ; li s2,128 ; jal tramp_alloc_raw_malloc *)
    zstep. zstep. zstep.
    eapply KM; [exact PNZ| exact C].
  - assert (C : 4194304 < mv_live v + 128) by (clear -B1 RL LIVE; Z.div_mod_to_equations; lia).
    zstep. eapply KR; [exact PNZ| exact C].
Qed.

(** +0x10f4: back from malloc (a0 = the block A, or 0): the NULL test ; memset(A, 0, 128) ; the header words and V's arena / live ;
    s1 := A + 16 ; inflateCopy(A + 16, the source) *)
Lemma ic23_s2 : forall (Q : machine_state -> Prop) (SP pv A : Z) (v : vmc) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= A < 2^64 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  (A <> 0 -> rw_cells psegs m A [CB 128 junk] /\ A + 128 <= SP) ->
  (* exit G: no grant: the accounting tail, s11 as it came *)
  (A = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IC_RET_MALLOC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 128) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit C: at inflateCopy's entry: a0 = A + 16 (the zeroed 112 bytes), a1 = the source *)
  (forall (m' : word -> option byte) (y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word), A <> 0 ->
     VAT psegs m' (SP + 520) (set_arena v A (mv_live v + 128)) ->
     rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 128); CB 112 (repeat (Z_to_bv 8 0) 112)] ->
     munch [(A, A + 128); (SP + 520 + 176, SP + 520 + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IC_RET_COPY) (Z_to_bv 64 SP) x3 x4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 pv)
                      y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 128) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 AddrP.f_inflateCopy) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IC_RET_MALLOC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 128) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IC_RET_MALLOC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR AR V WF MI BLK KG KC.
  unfold P_IC_RET_MALLOC, P_IC_RET_COPY, P_ACCT in *.
  pose proof (wf_live v WF) as RL. pose proof (wf_arena v WF) as RA. unfold zu64 in RL, RA.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec A 0) as [AZ|ANZ].
  { subst A. br_f B0. clear B0. zstep. apply KG. reflexivity. }
  br_t B0. clear B0.
  destruct (BLK ANZ) as [BK ASP]. clear BLK.
  pose proof (munch_refl [(A, A + 128); (SP + 520 + 176, SP + 520 + 192)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s1,a0 ; li a2,128 ; li a1,0 ; jal memset *)
  zstep. zstep. zstep. zstep.
  vat_open V.
  call (memset_specZ23 A 0 128); [lia| lia| lia| lia| exact BK| exact MI|].
  rename MI0 into MI.
  change (0 mod 256) with 0 in POST.
  pose proof (zero_block_split112 _ A POST) as [BH BP]. clear POST.
  (* ld a0,696(sp) ; sd s2,8(s1) ; sd a0,0(s1) ; ld a0,704(sp) ; add a0,a0,128 ; sd s1,696(sp) ; sd a0,704(sp) ; add s1,s1,16 ;
     mv a0,s1 ; mv a1,s0 ; jal inflateCopy *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply KC; [exact ANZ| unfold set_arena; vat_close; exact V| | exact MU| exact WM| exact MI].
  apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 128)] [CB 112 (repeat (Z_to_bv 8 0) 112)])).
  split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. assumption.
Qed.

(** +0x1138: back from inflateCopy: s0 := rc ; dsl_note(V, "inf_copy rc=%d\n", rc) *)
Lemma ic23_s3 : forall (Q : machine_state -> Prop) (SP : Z) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IC_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 r x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 AddrP.a_target_run_22) r x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IC_RET_COPY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_IC_RET_COPY, P_IC_RET_NOTE in *.
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** +0x1150: back from dsl_note: rc <> 0 -> +0x1730 ; else a3 := hn ; a0 := V ; a1 := 4 (K_INF) ; a2 := s1 (the copy) ; jal dsl_hput *)
Lemma ic23_s4 : forall (Q : machine_state -> Prop) (SP rcz : Z) (hw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> -2^31 <= rcz < 2^31 -> rw_cells psegs m (SP + 280) [C8 hw] ->
  (rcz <> 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IC_T1730) fc None m (seg_rom psegs))) ->
  (rcz = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_IC_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 4) x9 hw x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_dsl_hput) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IC_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC HW KF KP. unfold P_IC_RET_NOTE, P_IC_T1730, P_IC_RET_HPUT in *.
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. clear B0. zstep. zstep. zstep. zstep. zstep. apply KP. reflexivity.
  - if_cases B0; [apply KF; exact RNZ|]. exfalso. zify_cond B0.
    change 18446744073709551615 with (Z.ones 64) in B0. rewrite Z.land_ones in B0 by lia.
    clear -B0 RC RNZ. Z.div_mod_to_equations. lia.
Qed.

(** +0x1168: back from dsl_hput: s11 := 0 ; j +0x3acc (11-15 P_cpputO.cpput_s1) *)
Lemma ic23_s5 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 0) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IC_RET_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_IC_RET_HPUT, P_ACCT in *.
  zstep. zstep. exact K.
Qed.

(** +0x1730: the LIBERR exit: s11 := 1 ; j +0x3acc (11-15 P_cpputO.cpfail_s) *)
Lemma ic23_fail : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 1) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IC_T1730) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_IC_T1730, P_ACCT in *.
  zstep. zstep. exact K.
Qed.

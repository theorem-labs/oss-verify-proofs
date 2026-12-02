(*                         (                    ; for the AU site proof                              ): the AU twin
                                 ,                     placed ASan r2 text (md5         ) by            's                    
   (paths and AddrA -> AddrAU only, 0 REVIEW lines); r2 AU tramp_alloc_count / tramp_alloc_extend are the same 3 / 22
   instructions. Statements and proofs unchanged. Original header: *)
(*               (            ,             ),             the r2 twin of the 11-15 ASan                         (       ,
   replay-free), relabelled by           's               (6 RENAME rows:         to d_tramp_X), 11-15 names kept.
   r2 renamed             to tramp_alloc.c (            to tramp_alloc_X; BYTECMP: absent by name); the r2 ASan code is
   the 11-15 code instruction for instruction (             asan: tramp_alloc_count 3 insns, tramp_alloc_extend 22 insns),
   and its auipc + offset targets are the r2 objects of the same roles: tramp_alloc_count+0x0 lands on d_tramp_n
   (= PAEF_BLOCK + 8), tramp_alloc_extend+0x2c on d_tramp_ext (= PAEF_EXT), +0x40 on d_tramp_ext_len (= PAEF_BLOCK + 16).
   Changes from the 11-15 text: the imports (r2 vocabulary: ShadowA / StackA from D17b/DUA/Tr2), this header and the
   code comments (symbol plus offset). Statements and proofs unchanged.
   Original header:            ((e) the ASan spine, r0 DRAFT,           ):            's entries target_run calls, on the
   dsl ASan image in the footprint form (evtF over RNG); the twins of           The allocator file is not instrumented,
   so the code is U's at the ASan addresses: the count entry (3 insns) here; the extend entry calls memcpy through
   ASan's interceptor (__interceptor_trampoline_memcpy), whose footprint contract it waits on. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: StepF's zstep and the evtF branch tactics *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** tramp_alloc_count: auipc a0; lw a0,(PAEF_BLOCK + 8); ret *)
Lemma A_aef_count_spec : forall (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (bits : word) (n : Z),
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> 0 <= n < 2^31 ->
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  evtF psegs RNG
    (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (ret_pc ra) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 paef_count_entry) fc None m (seg_rom psegs)).
Proof.
  intros until n. intros NC Hn RIMG.
  unfold paef_count_entry, PAEF_BLOCK in *.
  match type of NC with rw_cells _ _ ?A _ => replace A with AddrAU.d_tramp_bits32%Z in NC by reflexivity end.
  zstep. zstep.
  replace (sx32 (Z_to_bv 64 n)) with (Z_to_bv 64 n : word)
    by (unfold sx32; f_equal; rewrite unsigned_lit by lia; rewrite swrap32_id by lia; reflexivity).
  zstep. apply evtF_done. reflexivity.
Qed.

(* ================================================================= *)
(** ** tramp_alloc_extend (22 insns; frame 16; memcpy through the interceptor) *)
(* ================================================================= *)
(*  +0x0: mv a2,a0 ; lui a3,1 ; seqz a0,a0 ; bltu a1,a3,+0x14 ; lui a1,1 ; +0x14: addi sp,-16 ; sd ra,8 ; sd s0,0 ;
    addi a0,-1 ; and s0,a0,a1 ; beqz s0,+0x40 ; a0 = PAEF_EXT ; mv a1,a2 ; mv a2,s0 ;
    jal __interceptor_trampoline_memcpy ; +0x40: sd s0,(PAEF_BLOCK+16) ; ld ra ; ld s0 ; addi sp,16 ; ret *)

(** its frame, and the interceptor's stack window below it *)
Definition AEF_EXT_STK : Z := 16 + 4096.   (* 4096 = D6A/Callee6a.AM_STK *)

Definition A_aef_extend_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo n' : Z) (ext' : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - AEF_EXT_STK, bv_unsigned sp);
              (shadow_of (bv_unsigned sp - AEF_EXT_STK), shadow_of (bv_unsigned sp));
              (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp) /\ stk_shz0 psegs m' (bv_unsigned sp) AEF_EXT_STK
    /\ rw_cells psegs m' (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 n')]
    /\ rw_cells psegs m' PAEF_EXT [CB 4096 ext'].

(** the NULL call (config_len <= 2): tramp_alloc_extend(NULL, 0) installs the empty extension; memory changes only in
    the frame and the extension length cell *)
Lemma A_aef_extend_null_spec : forall (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (el : word) (ext : list byte),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - AEF_EXT_STK -> AddrAU.img_hi <= lo ->
  rw_cells psegs m (PAEF_BLOCK + 16) [C8 el] -> rw_cells psegs m PAEF_EXT [CB 4096 ext] ->
  mem_inv psegs m -> stk_shz0 psegs m (bv_unsigned sp) AEF_EXT_STK ->
  shadow_of (bv_unsigned sp) + 1 <= bv_unsigned sp - AEF_EXT_STK ->
  a0 = Z_to_bv 64 0 -> a1 = Z_to_bv 64 0 ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  evtF psegs RNG (A_aef_extend_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo 0 ext m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 paef_extend_entry) fc None m (seg_rom psegs)).
Proof.
  intros until ext. intros ST LO LOI EL EXT MI SZS SHS -> -> RSTK RIMG.
  unfold paef_extend_entry, PAEF_BLOCK, PAEF_EXT, AEF_EXT_STK in *.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrAU.d_tramp_ext_len%Z in EL by reflexivity end.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold stk_shz0, shz0 in SZS.
  assert (SZL : shadow_of (bv_unsigned sp - (16 + 4096)) + Z.of_nat (length (repeat (Z_to_bv 8 0) (nshz (bv_unsigned sp - (16 + 4096)) (16 + 4096))))
                <= shadow_of (bv_unsigned sp) + 1).
  { rewrite repeat_length. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  assert (SZ0 : AddrAU.img_hi <= shadow_of (bv_unsigned sp - (16 + 4096))).
  { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  pose proof (munch_refl [(bv_unsigned sp - (16 + 4096), bv_unsigned sp);
                          (shadow_of (bv_unsigned sp - (16 + 4096)), shadow_of (bv_unsigned sp));
                          (AddrAU.d_tramp_ext, AddrAU.d_tramp_ext + 4096); (AddrAU.d_tramp_armed + 16, AddrAU.d_tramp_armed + 24)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep. if_true.
  carve_frame 16%nat ST.
  zstep. zstep. zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (Z.land ?x 0)] => replace (Z.land x 0) with 0%Z by (rewrite Z.land_0_r; reflexivity) end.
  zstep. if_true.
  zstep. zstep.
  zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
  apply evtF_done. unfold A_aef_extend_post, PAEF_BLOCK, PAEF_EXT, AEF_EXT_STK.
  do 16 eexists. split; [reflexivity|].
  repeat (split; [eassumption|]). eassumption.
Qed.

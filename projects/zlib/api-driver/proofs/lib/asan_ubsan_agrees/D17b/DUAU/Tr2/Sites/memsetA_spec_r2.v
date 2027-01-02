(*                                AU SITE memsetA_spec_r2 (        R3,    ,     ,    ;            's assignment       ,        
                         ; module D17b.DUAU.Tr2.Sites.memsetA_spec_r2). 11-15 source (the ASan+UBSan build, replay-free copy):
                                                                      l.22-24 (memsetA_ws), l.27-41 (memsetA_post), l.44-63
   (Lemma memsetA_spec, in a Section with Hypothesis MSETR : D6A.CalleeR6a.asan_memset_run6aR). Carried to the r2 ASan+UBSan
   pin 82286177: the address table and image D17b/DUAU/{AddrAU, DAUImg} (     ), the AU vocabulary D17b/DUAU/Tr2/{ShadowA, StackA,
   LayoutA, D6A/RtCellsA, D6A/Callee6a, D6A/CalleeF6a} (     ); __asan_memset's entry Callee6a.A6A_ASAN_MEMSET (= AddrAU's
   f___asan_memset); the 11-15 image range rng RNG                  is the r2 one by name (AddrAU.img_lo, img_hi - img_lo, as
   dsl_u8_specA_r2 / setshA_spec_r2). As setshA_spec_r2, this states the lemma's CONCLUSION; the callee-walk premise (the AU
   twin of CalleeR6a,             ) is the prover's. Nothing stronger. Callers: AU_S02_R (target_run+0x544, +0x5ac), and every
   AU segment that calls __asan_memset (E0a, E0, S0, arms 8, 24, 27). Use as a Section Hypothesis named memsetA_spec_r2 :
   memsetA_spec_r2_stmt. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

(** what memset writes: the destination, its 4096-byte stack window below sp and that window's shadow (ASpCallee.v l.22) *)
Definition memsetA_ws (dst n SP : Z) : list (Z * Z) :=
  [(dst, dst + n); (SP - 4096, SP); (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))].

(** memset's post at the kit's return state, munch-shaped, with sp as the integer SP (ASpCallee.v l.27) *)
Definition memsetA_post {rc : runConstT} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (mem : word -> option byte) (SP dst c n : Z) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mem' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None mem' (seg_rom psegs)
    /\ munch [(dst, dst + n); (SP - 4096, SP);
              (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))] mem mem'
    /\ wmono psegs mem mem' /\ mem_inv psegs mem'
    /\ rw_cells psegs mem' dst [CB (Z.to_nat n) (repeat (E1.MemFill.ms_bb c) (Z.to_nat n))]
    /\ stk_shz0 psegs mem' SP 4096
    (* the stack window stays mapped (the next memset's premise) *)
    /\ E1.MemRel.mapped mem' (SP - 4096) 4096.

(** 11-15 ASpCallee.memsetA_spec (l.44), its conclusion over the AU vocabulary *)
Definition memsetA_spec_r2_stmt {rc : runConstT} : Prop :=
  forall (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (SP dst c n : Z) (junk : list byte),
    sp = Z_to_bv 64 SP -> 0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 -> 0 <= c < 2 ^ 64 ->
    rw_cells psegs mem dst [CB (Z.to_nat n) junk] ->
    (0 < n -> shz psegs mem dst n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win mem dst n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mem -> mem_inv psegs mem ->
    HIGHMEM_LO <= SP - 4096 -> SP <= 2 ^ 47 ->
    stk_shz0 psegs mem SP 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped mem (SP - 4096) 4096 ->
    (dst + n <= SP - 4096 \/ SP <= dst) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 c -> a2 = Z_to_bv 64 n ->
    rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    rng RNG (SP - 4096) 4096 -> rng RNG dst n ->
    (0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG dst n) ->
    evtF psegs RNG (memsetA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem SP dst c n)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.A6A_ASAN_MEMSET) fc None mem (seg_rom psegs)).

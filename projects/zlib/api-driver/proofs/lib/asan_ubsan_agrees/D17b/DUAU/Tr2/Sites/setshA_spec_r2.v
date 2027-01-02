(*                                AU SITE setshA_spec_r2 (        R3,    ,     ,    ;            's word       ; module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.setshA_spec_r2). 11-15 source (the ASan+UBSan build, replay-free copy):
                                                                    l.34-40 (setshA_post) and l.70-79 (Lemma setshA_spec).
   Carried to the r2 ASan+UBSan pin 82286177: the address table and image D17b/DUAU/{AddrAU, DAUImg} (     ), the AU
   vocabulary D17b/DUAU/Tr2/D6A/Callee6a (           's tree); the 11-15 image range rng RNG                  is the r2 one by
   name (AddrAU.img_lo, img_hi - img_lo, as dsl_u8_specA_r2). The 11-15 lemma is stated over a callee-walk premise
   CalleeSF6a.set_shadow_run6aF e v (not yet ported to AU); this site states the INSTANCE the X walk uses, e = __asan_set_shadow_f8,
   v = 0xf8 (11-15 A_tr_X.v l.107 calls setshA_spec with D6A/AsanSetShF6a.set_shadow_f8_run6aF : set_shadow_run6aF A6A_SETSHF8 0xf8,
   AsanSetShF6a.v l.108). Nothing stronger. Callers: AU_S11_X (target_run+0x3d7c). Proof owner: the AU kit port (           ,
              's           ). Use as a Section Hypothesis named setshA_spec_r2 : setshA_f8_r2_stmt.
   EDITION 2 (                 ,            's request for AU_S01_T,             ): APPENDED setshA_00_r2_stmt, the same
   instance shape at e = __asan_set_shadow_00, v = 0 (11-15 D6A/AsanSetShF6a.v l.82 set_shadow_00_run6aF : set_shadow_run6aF
   A6A_SETSH00 0; __asan_set_shadow_00 BYTECMP equal 6/6). Caller: AU_S01_T's T2 (target_run+0x2d8, a0 = V's shadow, a1 = 81).
   setshA_post and setshA_f8_r2_stmt are unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.   (* LAST *)
Open Scope Z_scope.

(** set_shadow's post at the kit's return state: a0 = dst, the window [dst, dst + n) filled with v (11-15 ASpKitX.v l.34) *)
Definition setshA_post {rc : runConstT} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (mem : word -> option byte) (dst n v : Z) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mem' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None mem' (seg_rom psegs)
    /\ munch [(dst, dst + n)] mem mem' /\ wmono psegs mem mem' /\ mem_inv psegs mem'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.filled mem' dst (dst + n) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb v).

(** 11-15 ASpKitX.setshA_spec (l.70) at e = __asan_set_shadow_f8, v = 0xf8 *)
Definition setshA_f8_r2_stmt {rc : runConstT} : Prop :=
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (dst n : Z),
    0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped mem dst n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.rt_real_memset mem ->
    mem_inv psegs mem -> a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 n ->
    rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    rng RNG dst n ->
    evtF psegs RNG (setshA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem dst n 0xf8)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_set_shadow_f8) fc None mem (seg_rom psegs)).

(** EDITION 2: 11-15 ASpKitX.setshA_spec (l.70) at e = __asan_set_shadow_00, v = 0 (AsanSetShF6a.v l.82) *)
Definition setshA_00_r2_stmt {rc : runConstT} : Prop :=
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (dst n : Z),
    0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped mem dst n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.rt_real_memset mem ->
    mem_inv psegs mem -> a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 n ->
    rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    rng RNG dst n ->
    evtF psegs RNG (setshA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem dst n 0)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_set_shadow_00) fc None mem (seg_rom psegs)).

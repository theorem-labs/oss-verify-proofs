(* RETARGET r1 (          for            , piece             ,                  ): no image literal in this text; the
   class entries A_STKMALLOC are AddrAU names (f___asan_stack_malloc_0/1/2/3/5, all in      's AddrAU). Census of the r2
   ASan+UBSan pin (objdump, symbol names only): target_run -> __asan_stack_malloc_5 / __asan_stack_free_5; dsl_note,
   dsl_vnote, dsl_ser_u32, inflate, inflateBack -> _0; build_tree, dsl_serialize -> _1; compress2_z, uncompress2_z,
   inflate_table -> _2; dsl_vnote_v -> _3: the classes of stkm_class (0, 1, 2, 3, 5), unchanged. target_run asks class 5
   for 1568 bytes (11-15: 1120), within fk_fsize 5 = 2048. SM_STK (4096) and sm_clob unchanged: the sanitizer runtime is
   byte-equal to 11-15 up to address immediates (                                    ). *)
(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                           ,                
   11-15 ASan+UBSan text D17b/Both/D6A/FrameA.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(*           (ASan line, statement layer part 1c,           ; r11 (10-31,        's proposal C): stack_malloc_run6aP's
   placed frame also has a WRITABLE slot flag byte (the epilogue stores 0 there); r10 (10-31,        's proposal A for inflate_table):
   ADDS stack_malloc_run6aP, the same contract whose fresh frame is also PLACED: inside the fake region's frame area,
   its slot flag inside the flag area, and neither inside a block of LB (AFake_iface.afake_lb's text for the new
   frame); stack_malloc_run6aP_r9 weakens it to stack_malloc_run6a, which stays unchanged; r9: fk_keep keeps every live block, heap blocks too; r8: the post also keeps the callers' live fake frames and their shadow (fk_keep): agree_out over fake_out alone let the call change them, and dsl_step's V lives in target_run's fake frame; r7: the fresh frame lies in client memory (AsanW/ABase.ablk, the two ASan windows; sm0_postP has it), which separates it from its own shadow; r6: the post also gives mem_inv of the new memory (AFake_arep.sm0_postP has it), which every walk step after the call needs; r5: the fresh frame's BYTES are writable too (AFake_arep.sm0_postP's shape: 3 words, junk, the flag pointer), as the prologue writes its header there; r4: stack_malloc's fresh frame also has WRITABLE shadow (ShadowWrA.shw), which every prologue stores its redzone pattern into; r3: fake_release_a's flag premise is the memory's own byte,
   m' (flag) = Some 0, as the epilogue's store leaves it, not mrd through the image; r2 after mmap-port's        review: stack_malloc_run6a
   also takes tp = RATP_A (the runtime finds the thread's fake stack through __tls_get_addr), mem_inv, and its 4 KiB
   stack window inside the thread stack, ATOP + 4096 + SM_STK <= sp <= al_top L, clear of the fake stack): the FAKE-frame form. The use-after-return flag is 1
   after start-up (StackA.uar_on), so a function whose frame holds addressable locals gets the frame from
   __asan_stack_malloc_<c>(size), class c, frame size 2^(6+c) (AFake_iface.fk_fsize), or the real stack when that
   returns 0. Its epilogue poisons the frame's shadow with f5 and clears the frame's slot flag, whose address the
   runtime stored in the frame's last word.
   The heap representation carries the fake stack: a live fake frame is the block FKB c F (fk_fsize c) of its block
   list (AsanW/AFake_iface.AFAKE). Statements only: [stack_malloc_run6a c] is A-RT's to prove (mmap-port, from the
   u2h-s16 sources AFake_sm0 / sm2), [fake_release_a] is the heap side's (         , from AFake_arep.fake_release_P);
   the walks take both as Section hypotheses over the heap predicate [AHEAPa]. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* the classes the dsl ASan image calls (mmap-port's census) *)
Definition A_STKMALLOC (c : Z) : Z :=
  if c =? 0 then AddrAU.f___asan_stack_malloc_0 else
  if c =? 1 then AddrAU.f___asan_stack_malloc_1 else
  if c =? 2 then AddrAU.f___asan_stack_malloc_2 else
  if c =? 3 then AddrAU.f___asan_stack_malloc_3 else
  if c =? 5 then AddrAU.f___asan_stack_malloc_5 else 0.
Definition stkm_class (c : Z) : Prop := c = 0 \/ c = 1 \/ c = 2 \/ c = 3 \/ c = 5.

(* the real stack the runtime entry itself may use below the caller's sp (AFake_arep.SM_STACK) *)
Definition SM_STK : Z := 4096.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Definition sm_clob : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(* the fake stack region and its shadow: what stack_malloc may change besides its own real-stack frame *)
Definition fake_out (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) : list (Z * Z) :=
  [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ);
   (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ / 8)].

Notation FKBa c F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).

Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate ->
                  list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.

(* r8/r9: every live block of LB (heap blocks and the callers' fake frames) and the fake frames' shadow keep their
   bytes: the call takes a free slot and writes only it, its shadow and the class's metadata, though the fake frames lie
   inside fake_out (r9: all blocks, as the interface does not place the heap blocks outside the fake region) *)
Definition fk_keep (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (m m' : word -> option byte) : Prop :=
  forall a, 0 <= a < 2^64 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LB a
     \/ exists a', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake LB a' /\ a = shadow_of a') ->
    m' (Z_to_bv 64 a) = m (Z_to_bv 64 a).

(* r9: the same for a callee that also writes inside live blocks, in its own ranges [W] ((start, length) pairs, as
   agree_out's), e.g. inflate_table's three state areas: everything else of the live blocks and of the fake frames'
   shadow keeps its bytes *)
Definition fk_keep_out (W : list (Z * Z)) (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
    (m m' : word -> option byte) : Prop :=
  forall a, 0 <= a < 2^64 -> ~ in_franges W a ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LB a
     \/ exists a', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake LB a' /\ a = shadow_of a') ->
    m' (Z_to_bv 64 a) = m (Z_to_bv 64 a).

(* __asan_stack_malloc_<c>(n), n <= the class's frame size: a fresh fake frame F (its block joins the list, its shadow
   is zero, its last word holds its slot flag's address), or 0 (no frame; the caller uses the real stack) *)
Definition stack_malloc_run6a (c : Z) : Prop :=
  forall L RNG st LB (m : word -> option byte) (regs : bvmap 5 word) (sp n : Z) (ra : word),
    stkm_class c ->
    AHEAPa L RNG st LB m -> uar_on s6a_segs m -> shbase_ok s6a_segs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs m ->
    ATOP + 4096 + SM_STK <= sp -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    stk_shz0 s6a_segs m sp SM_STK -> mapped m (sp - SM_STK) SM_STK ->
    0 < n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c ->
    ret_ok ra -> reg_get regs 1 = ra -> reg_get regs 2 = zw sp -> reg_get regs 4 = zw RATP_A -> reg_get regs 10 = zw n ->
    exists regs' m' F,
      msteps s6a_segs (mkst regs (zw (A_STKMALLOC c)) m s6a_rom) (mkst regs' ra m' s6a_rom)
      /\ reg_get regs' 10 = zw F /\ reg_get regs' 2 = zw sp
      /\ (forall r : reg, reg_in r sm_clob = false -> getr regs' r = getr regs r)
      /\ agree_out (fake_out L ++ stk_out sp SM_STK) m m' /\ fk_keep LB m m'
      /\ (forall x, m x <> None -> m' x <> None)
      /\ stk_shz0 s6a_segs m' sp SM_STK
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs m'
      /\ ((F = 0 /\ AHEAPa L RNG st LB m')
          \/ (0 < F /\ F mod 64 = 0
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F (F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)
              /\ AHEAPa L RNG st (FKBa c F :: LB) m'
              /\ shz0 s6a_segs m' F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)
              /\ shw s6a_segs m' F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)
              /\ exists (j0 j1 j2 : word) (junk : list byte),
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs m' F
                     [C8 j0; C8 j1; C8 j2; CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c - 32)) junk;
                      C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L c F))])).

(* r10: the same, with the fresh frame and its slot flag placed (a callee that writes its fresh frame and flag, e.g.
   inflate_table, shows those writes inside fake_out and outside every live block with these) *)
Definition stack_malloc_run6aP (c : Z) : Prop :=
  forall L RNG st LB (m : word -> option byte) (regs : bvmap 5 word) (sp n : Z) (ra : word),
    stkm_class c ->
    AHEAPa L RNG st LB m -> uar_on s6a_segs m -> shbase_ok s6a_segs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs m ->
    ATOP + 4096 + SM_STK <= sp -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    stk_shz0 s6a_segs m sp SM_STK -> mapped m (sp - SM_STK) SM_STK ->
    0 < n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c ->
    ret_ok ra -> reg_get regs 1 = ra -> reg_get regs 2 = zw sp -> reg_get regs 4 = zw RATP_A -> reg_get regs 10 = zw n ->
    exists regs' m' F,
      msteps s6a_segs (mkst regs (zw (A_STKMALLOC c)) m s6a_rom) (mkst regs' ra m' s6a_rom)
      /\ reg_get regs' 10 = zw F /\ reg_get regs' 2 = zw sp
      /\ (forall r : reg, reg_in r sm_clob = false -> getr regs' r = getr regs r)
      /\ agree_out (fake_out L ++ stk_out sp SM_STK) m m' /\ fk_keep LB m m'
      /\ (forall x, m x <> None -> m' x <> None)
      /\ stk_shz0 s6a_segs m' sp SM_STK
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs m'
      /\ ((F = 0 /\ AHEAPa L RNG st LB m')
          \/ (0 < F /\ F mod 64 = 0
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F (F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)
              /\ AHEAPa L RNG st (FKBa c F :: LB) m'
              /\ shz0 s6a_segs m' F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)
              /\ shw s6a_segs m' F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)
              /\ (exists (j0 j1 j2 : word) (junk : list byte),
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs m' F
                     [C8 j0; C8 j1; C8 j2; CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c - 32)) junk;
                      C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L c F))])
              (* r10: the placement *)
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864 <= F
              /\ F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c
                   <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 4096
                   <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L c F
                   < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864
              /\ (forall a, (F <= a < F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c
                             \/ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L c F) ->
                            ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LB a)
              (* r11: the slot flag byte is writable (the epilogue's [sb zero]; AFAKE's dc_at covers the flag area) *)
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at s6a_segs m'
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L c F) 1)).

Lemma stack_malloc_run6aP_r9 : forall c, stack_malloc_run6aP c -> stack_malloc_run6a c.
Proof.
  intros c H L RNG st LB m regs sp n ra C HP UO SB MI S1 S2 SZ MP N RA R1 R2 R4 R10.
  destruct (H L RNG st LB m regs sp n ra C HP UO SB MI S1 S2 SZ MP N RA R1 R2 R4 R10)
    as (regs' & m' & F & RUN & A & B & CL & AO & FK & GR & SZ' & MI' & [Z0 | (P0 & P1 & P2 & P3 & P4 & P5 & P6 & _)]).
  - exists regs', m', F. repeat (split; [assumption|]). left. exact Z0.
  - exists regs', m', F. repeat (split; [assumption|]). right. repeat (split; [assumption|]). exact P6.
Qed.

(* the epilogue's release: once the frame's slot flag is 0, the frame leaves the block list, whatever the frame's
   bytes and their shadow now hold (f5 after the poisoning) *)
Definition fake_release_a : Prop :=
  forall L RNG st LB (m m' : word -> option byte) c F,
    AHEAPa L RNG st (FKBa c F :: LB) m ->
    agree_out [(F, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c);
               (shadow_of F, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c / 8);
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L c F, 1)] m m' ->
    (forall x, m x <> None -> m' x <> None) ->
    m' (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L c F)) = Some (Z_to_bv 8 0) ->
    AHEAPa L RNG st LB m'.

End FXG.

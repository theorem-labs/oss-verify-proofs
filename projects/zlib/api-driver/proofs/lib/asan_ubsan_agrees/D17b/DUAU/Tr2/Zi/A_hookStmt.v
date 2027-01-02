(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Zi/A_hookStmt.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Zi/A_hookStmt.v (            unreplayed edition, md5
   c8114662b6c151c60fddd6eb8df6bd1f) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RETARGET r1 (           ,                    +              ): rng RNG                  (the 11-15 image [img_lo, img_hi)) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) (2 places). *)
(* BOTH-image twin of                     (b5 (                ), seat of             ,           ): made from the ASan
   template by rule: the Require lines of bound texts gain `.Both.`, and the judged literals of              
   NOT BUILT when handed in. The comments below are the ASan template's: the addresses, instruction counts and
   offsets they quote are the ASan image's. *)
(* reloc14 dde19bdbc274efb7051bc37011f83e1e *)
(* pc-inflate (ASan (B),          's        fit item (d)): THE HOOK CONTRACTS on the set-16 dsl ASan image, in the
   footprint form (D6A/ImplA.implMDA): the twins of DU/Zi/HookU's zalloc_hookU / zfree_hookU, in the form of
   DUA/Sp/A_zallocA's dsl_zalloc_specA. The ASan bodies (asanB/A-hooks.s):
   - fa_zalloc_hook (       , 37 insns, frame 32): fa_n++;               () (       , a leaf:         and the
     schedule bit); denied -> 0; else s0 = items * size (slli; slli; mulhu) and                     (s0 + 32)
     (= j __interceptor_trampoline_malloc = AMALLOC_SYM); the header store sd s0,0(a0) behind its shadow check (lbu;
     bnez -> __asan_report_store8); returns a0 + 32. The malloc call is made with s0 = items * size < 2^32, far below
     sp, so ASan's unwinder stops at once and the recorded trace is [AMALLOC_PC; A_HOOK_MRA] (two al_U premises, as
     dsl_zalloc's).
   - fa_zfree_hook (       , 4 insns, no frame): address = NULL -> ret; else a tail call to
     __interceptor_trampoline_free (AFREE_SYM) with a0 = address - 32. free runs with the CALLER's sp, s0 and ra, so
     the unwinder premise is the caller's, passed through as AMalloc_iface.afree_stmt states it.
   Model side: ONE [zalloc hk items size] / [zfree hk b] of ZHooksD.hooksD under zliftD over (amallocD RESV, afreeD),
   as on U. The hook's image writes (fa_n,          's tick) and the     block it reads lie in the heap interface's
   client ranges (hook_ciA): malloc keeps them, and the heap's frame rule lets the hook write them. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).

Definition A_FA_ZALLOC : Z := AddrAU.f_fa_zalloc_hook.            (**         *)
Definition A_FA_ZFREE : Z := AddrAU.f_fa_zfree_hook.              (**         *)
(** the return address of the hook's malloc call (jal                     ): the unwinder's second frame *)
Definition A_HOOK_MRA : Z := AddrAU.f_fa_zalloc_hook + 0x5c.     (**         *)
(** the header the hook puts before the pointer it returns (ZHooksD.req_fa's 32) *)
Definition HOOK_HDR_A : Z := 32.
(** the hook's frame (32) and malloc's stack below it *)
Definition HOOK_STACK_A : Z := 32 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK.

(** the image cells the zalloc hook reads or writes, each inside one client range of the heap interface: dsl.c's fa_n,
             's block (armed, bits32,      , ext_len) and         *)
Definition hook_ciA (CI : list (Z * Z)) : Prop :=
  (exists iv, In iv CI /\ fst iv <= AddrAU.d_fa_n /\ AddrAU.d_fa_n + 4 <= snd iv)
  /\ (exists iv, In iv CI /\ fst iv <= PAEF_BLOCK /\ PAEF_BLOCK + 24 <= snd iv)
  /\ (exists iv, In iv CI /\ fst iv <= PAEF_EXT /\ PAEF_EXT + PAEF_EXT_MAX <= snd iv).

(** the client addresses the zalloc hook writes:          's tick (     ) and fa_n (HookU.hook_X) *)
Definition hook_XA (a : Z) : Prop :=
  (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) \/ (AddrAU.d_fa_n <= a < AddrAU.d_fa_n + 4).

Section HookA.
  Context {rc : runConstT}.

  (** what a hook call keeps for its caller: every client address of the heap interface at the caller's sp, but X *)
  Definition hpresA (CI : list (Z * Z)) (LB : list ablock) (sp : Z) (X : Z -> Prop) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a -> ~ X a ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  (** the model's allocation oracle (HookU's [garb]): a grant's initial contents; G0 at the arm level *)
  Variable garb : Z -> Z -> Z.

  (** [zalloc_hookA]'s post; [r] = (the zmodel's answer, d'). Back at ra with a0 = the grant's address + 32 (NULL when
      denied), every callee-saved register kept; the tick advanced once (granted or denied); a grant's block [b] = the
      tick, at the FRONT of the table, its heap block at the front of the list, its 8-byte header = items * size and
      its body cells;          's cells at d'; every client address but [hook_XA] (the tick cell and fa_n) kept *)
  Definition zalloc_hook_postA (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (sp lo items size : Z) (m : mem)
      (r : option (N * (Z -> Z)) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(o, d') := r in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (nb : list (N * (aptrA * Z)))
           (NL : list ablock),
      ms' = MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1
                    (Z_to_bv 64 (match NL with [blk] => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr blk + HOOK_HDR_A
                                               | _ => 0 end))
                    a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      (* the D-state: the replay's grant prepended, one tick, nothing else *)
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (DslBytes.m32 (d_alloc_n d + 1))
      /\ match o with
         | None => nb = [] /\ NL = []
         | Some (b, _) => b = Z.to_N (d_alloc_n d)
                          /\ exists p A, nb = [(b, (p, req_fa items size))] /\ NL = [HB p A (req_fa items size)]
         end
      (* the heap: the grant's block joins at the front; its header, body and footprint *)
      /\ AHEAPa L RNG' (psa_m s') (NL ++ LB) m' /\ psa_so s' = psa_so s
      /\ (forall blk, In blk NL ->
            rw_cells psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr blk) [C8 (Z_to_bv 64 (items * size))]
            /\ (exists body, rw_cells psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr blk + HOOK_HDR_A)
                                      [CB (Z.to_nat (items * size)) body])
            /\ rng RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr blk) (req_fa items size)
            /\ rng RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr blk))
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (req_fa items size + 7)))
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'
      /\ hpresA CI LB sp hook_XA m m'.

  (** [zalloc_hookA]: fa_zalloc_hook(opaque, items, size) = ONE [zalloc hk items size] of the model under zliftD *)
  Definition zalloc_hookA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (m : mem)
           (ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (sp lo items size : Z),
      AHEAPa L RNG (psa_m s) LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV -> hook_ciA CI ->
      mem_inv psegs m -> stk psegs m lo sp -> ATOP + 4096 <= lo -> lo <= sp - HOOK_STACK_A -> sp mod 16 = 0 ->
      sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
      (* the unwinder at the hook's malloc call (s0 = items * size, below sp): it stops at once *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_HOOK_MRA] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
      (*          's statics and the schedule *)
      aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      (* zlib's uInt arguments, and the malloc request amalloc_stmt admits *)
      0 <= items < 2^32 -> 0 <= size < 2^32 -> HOOK_HDR_A + items * size <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX ->
      (* the footprint: the stack from the run's floor to its top, the image *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_fa garb (fun hk => zalloc hk items size) d) s
        (zalloc_hook_postA ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG d s LB sp lo items size m)
        (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size)
                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 A_FA_ZALLOC) fc None m (seg_rom psegs)).

  (** [zfree_hookA]'s post: back at ra, callee-saved kept; b leaves the table and its heap block the list; the tick and
      everything else of the D-state unchanged; the heap's client addresses of the remaining blocks kept (free's
      aheap_pres) *)
  Definition zfree_hook_postA (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (p : aptrA) (b : N) (sp lo : Z) (m : mem)
      (r : unit * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(_, d') := r in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\   (* release path (              ): free below *)
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ d' = sd_blocks d (blk_remove b (d_blocks d))
      /\ AHEAPa L RNG' (psa_m s') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove p LB) m' /\ psa_so s' = psa_so s
      /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove p LB) sp m m'.

  (** [zfree_hookA]: fa_zfree_hook(opaque, address of block b + 32) = ONE [zfree hk b] under zliftD, for a block [b]
      of the D-state's table whose model pointer [p] is the heap block (HB p A n) the address came from *)
  Definition zfree_hookA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (m : mem)
           (ra gp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (sp lo A n rq : Z) (b : N) (p : aptrA) (tr : list Z),
      AHEAPa L RNG (psa_m s) LB m -> In (HB p A n) LB -> blk_lookup b (d_blocks d) = Some (p, rq) ->
      mem_inv psegs m -> stk psegs m lo sp -> ATOP + 4096 <= lo -> lo <= sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK ->
      sp mod 16 = 0 -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
      (* the unwinder at free: the caller's frame chain (a tail call), as afree_stmt asks *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC
        (Z_to_bv 64 sp) s0 ra tr ->
      bv_unsigned s0 <> sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
      rng RNG lo (sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_fa garb (fun hk => zfree hk b) d) s
        (zfree_hook_postA ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG d s LB p b sp lo m)
        (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (A + HOOK_HDR_A))
                 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 A_FA_ZFREE) fc None m (seg_rom psegs)).
End HookA.

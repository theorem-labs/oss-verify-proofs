(*                      (api r2         , ASan pin          =                            , lps         ): ARM 27 [op_mutate]
   of the r2 ASan target_run: THE CODE POINTS of the arm's segments and the four strings it passes. Port of the 11-15
           D17b/DUA/Sp/A27_pcA (      ) through           's relabel e5 (which left the interior points UNMAPPED): every
   offset below is re-read from the r2 ASan disassembly (my dis/asan_target_run.dis, reach list                        ,
   588 entries incl. the __asan_report tails). Same names as 11-15; the r2 register file is arm_regsA's (V in s10, the
   shadow base in s6, rc in s8, the frame in s1), and some frame words moved (op index 424, mode 248, out 568).
   Definitions only. Every proof here ends in Qed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A27_ENTRY : Z := (addr! (AddrA.f_target_run + 0xaec)).     (** = A_ARM_ENTRY 27: the inlined flag's bounds loads *)
Definition A27_F1 : Z := (addr! (AddrA.f_target_run + 0x19d8)).       (** the flag is taken (V.bits / V.nbits stored, a0 = pc,
                                                                            a2 = frame_end loaded): choice(3)'s bounds test *)
Definition A27_K1 : Z := (addr! (AddrA.f_target_run + 0x1a2c)).       (** after the inlined choice(3) (mode in the frame word
                                                                            248): sd s4,424(s1) *)
Definition A27_S2 : Z := (addr! (AddrA.f_target_run + 0x1a30)).       (** after the op index's store (424) *)
Definition A27_RET_HGET : Z := (addr! (AddrA.f_target_run + 0x1a4c)). (** ra of [jal dsl_hget] *)
Definition A27_R1 : Z := (addr! (AddrA.f_target_run + 0x1a68)).       (** src != NULL and length != 0: read 1 *)
Definition A27_K2 : Z := (addr! (AddrA.f_target_run + 0x2bd4)).       (** after read 1 (o16's low byte, a1) *)
Definition A27_K3 : Z := (addr! (AddrA.f_target_run + 0x2c10)).       (** after read 2 (o16's high byte << 8, a3) *)
Definition A27_K4 : Z := (addr! (AddrA.f_target_run + 0x2c48)).       (** after read 3 (l16's low byte, a7) *)
Definition A27_K5 : Z := (addr! (AddrA.f_target_run + 0x2c84)).       (** after read 4 (l16's high byte << 8, t0) *)
Definition A27_K6 : Z := (addr! (AddrA.f_target_run + 0x3934)).       (** after read 5 (the mask, a5) *)
Definition A27_CAP : Z := (addr! (AddrA.f_target_run + 0x395c)).      (** newn is known: the live cap *)
Definition A27_CAP2 : Z := (addr! (AddrA.f_target_run + 0x3978)).     (** the live cap holds: five scratch words *)
Definition A27_RET_MAL : Z := (addr! (AddrA.f_target_run + 0x3994)).  (** ra of [jal tramp_alloc_raw_malloc] *)
Definition A27_RET_MSET : Z := (addr! (AddrA.f_target_run + 0x39ac)). (** ra of [jal __asan_memset] *)
Definition A27_RET_MC : Z := (addr! (AddrA.f_target_run + 0x3a2c)).   (** ra of [jal __asan_memcpy] *)
Definition A27_FILL : Z := (addr! (AddrA.f_target_run + 0x4c14)).     (** mode 2: the fill's head *)
Definition A27_FL : Z := (addr! (AddrA.f_target_run + 0x4c40)).       (** the fill loop's head *)
Definition A27_J1 : Z := (addr! (AddrA.f_target_run + 0x4d14)).       (** mode 1: ld a7,168(s1) ; ld t2,144(s1) *)
Definition A27_J : Z := (addr! (AddrA.f_target_run + 0x4cb8)).        (** the join after the kind string, before the note *)
Definition A27_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x4cdc)). (** ra of [jal dsl_note] *)
Definition A27_RET_REP : Z := (addr! (AddrA.f_target_run + 0x4cf8)).  (** ra of [jal dsl_report] *)
Definition A27_RET_HPUT : Z := (addr! (AddrA.f_target_run + 0x4d0c)). (** ra of [jal dsl_hput] *)
Definition A27_X : Z := (addr! (AddrA.f_target_run + 0x5658)).        (** every way out: s6 = SHB, s4 = [424], the rc clamp
                                                                            and the accounting (inside the arm on ASan) *)
Definition A27_EXIT : Z := (addr! (AddrA.f_target_run + 0x56cc)).     (** the arm exit (the join), = the statement's exit *)
Definition A_FMT_mutate27 : Z := AddrA.d___str__76.   (** "mutate kind=%s mode=%u src=%lu off=%lu len=%lu mask=%02x\n" *)
Definition A_STR_zbuf27 : Z := AddrA.d___str__77.     (** "zbuf" *)
Definition A_STR_raw27 : Z := AddrA.d___str__78.      (** "raw" *)
Definition A_STR_out27 : Z := AddrA.d___str__39.      (** "  out" *)

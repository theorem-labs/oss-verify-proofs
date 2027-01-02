(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness MuslSys MuslSeal HarnessPro HarnessDefs
  HarnessTop HarnessCases GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzMem GzBridgesF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
Import ITree.Exc.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Section Top.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable gfuel : nat.
(** The leaf callees' stack budgets (GzH/GzStackTable's parameters). *)
Variable cs : gz_callee -> Z.
Variable xs : gz_xcallee -> Z.
(** The gz layer's stream relations and footprints at the instance. *)
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).

Local Notation gops := (ggops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).
Local Notation stack_of := (gzio_stack_of cs xs).
Local Notation GZS := (gzio_gz_stack cs xs).

(** What the harness's contract still rests on at the instance, in one place. *)
Record gz_machine_obligations : Prop := {
  ob_gzopen : gzopen_stmt psegs gops gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                genv gframe;
  ob_gzclose : gzclose_stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                 iblocks genv gframe wr_ok rd_eof;
  (** The stream relations survive writes that keep their blocks. *)
  ob_zrd_keep : zrd_keep_law psegs gaddr zrd dblocks;
  ob_zri_keep : zri_keep_law psegs gaddr zri iblocks;
  (** The API statements the switch's cases call (GzH/HarnessCases). *)
  ob_gztell : gztell_stmt psegs gops gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                genv gframe;
  ob_gzeof : gzeof_stmt psegs gops gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
               genv gframe;
  ob_gzoffset : gzoffset_stmt psegs gops gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                  genv gframe;
  ob_gzclearerr : gzclearerr_stmt psegs gops gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                    iblocks genv gframe;
  ob_gzrewind : gzrewind_stmt psegs gops gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                  genv gframe;
  ob_gzflush : gzflush_stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                 iblocks genv gframe wr_ok;
  ob_gzputc : gzputc_stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                iblocks genv gframe wr_ok;
  ob_gzsetparams : gzsetparams_stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout
                     dblocks iblocks genv gframe wr_ok;
  ob_gzputs : gzputs_stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                iblocks genv gframe wr_ok;
  ob_gzfwrite : gzfwrite_stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                  iblocks genv gframe wr_ok;
  ob_gzbuffer : gzbuffer_stmt psegs gops gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                  genv gframe;
  ob_gzseek : gzseek_stmt psegs gops gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                genv gframe;
  ob_gzerror : gzerror_stmt psegs gops gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                 genv gframe gclient;
  ob_gzgetc : gzgetc_stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                iblocks genv gframe rd_eof;
  ob_gzgetc_ : gzgetc__stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                 iblocks genv gframe rd_eof;
  ob_gzdirect : gzdirect_stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                  iblocks genv gframe rd_eof;
  ob_gzungetc : gzungetc_stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                  iblocks genv gframe rd_eof;
  ob_gzread : gzread_stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                iblocks genv gframe gclient rd_eof;
  ob_gzgets : gzgets_stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                iblocks genv gframe gclient rd_eof;
  ob_gzfread : gzfread_stmt psegs gops gfuel gzio_pc stack_of gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                 iblocks genv gframe gclient rd_eof;
  ob_case11 :
    case_stmt gops ghops gfuel gaddr GZS zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genv gframe gclient 11 }.

Hypothesis OB : gz_machine_obligations.

(** HarnessTop's [CASES] at the instance (GzH/HarnessCases.cases_all). *)
Lemma cases_inst : forall c, 0 <= c < 26 ->
  case_stmt gops ghops gfuel gaddr GZS zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genv gframe gclient c.
Proof.
  intros c Hc. destruct OB.
  pose proof (gzio_STK cs xs) as STK. pose proof g_env_laws as LAWS.
  pose proof g_cframe as L_cframe. pose proof g_fclient as L_fclient. pose proof g_csub as L_csub.
  pose proof g_fdrop_env as L_fdrop.
  pose proof (gzops_bind strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end)
    as GBIND.
  pose proof (gzops_ret strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end)
    as GRET.
  pose proof (g_vla_open_spec strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                i_end emit_out) as VLA_OPEN.
  pose proof (g_vla_close_spec strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                i_end emit_out) as VLA_CLOSE.
  pose proof g_rd_env as L_rd_env. pose proof g_wr_env as L_wr_env.
  eapply cases_all with (wr_ok := wr_ok) (rd_eof := rd_eof) (stack_of := stack_of); eassumption.
Qed.

Theorem fuzz_one_gz_ok :
  fuzz_one_gz_stmt strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel
    GZS.
Proof.
  intros until Data. intros ENV LO AL FRM A0 A1 DATA DRNG CLI DPOS DLO DLEN.
  eapply (fuzz_one_ok gops ghops gfuel gaddr stack_of GZS (gzio_STK cs xs) zrd zri d_tin d_tout i_tin i_tout
            dblocks iblocks genv gframe gclient g_env_laws g_cframe g_fclient g_cmono g_csub g_fdrop_env
            (gzops_bind _ _ _ _ _ _ _ _ _ _ _) (gzops_ret _ _ _ _ _ _ _ _ _ _ _)
            (br_MKSTEMP strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end)
            (br_CLOSE strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end)
            (br_REMOVE strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
               emit_out)
            (g_vla_open_spec _ _ _ _ _ _ _ _ _ _ _ emit_out) (g_vla_close_spec _ _ _ _ _ _ _ _ _ _ _ emit_out)
            (ob_gzopen OB) wr_ok rd_eof g_rd_env g_wr_env (ob_gzclose OB) cases_inst);
    eassumption.
Qed.

End Top.

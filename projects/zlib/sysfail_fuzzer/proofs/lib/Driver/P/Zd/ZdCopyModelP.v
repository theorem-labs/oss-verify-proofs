(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdInitHookP ZdInitModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeqCopyU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14 DeflPend.    
Import ListNotations.
Open Scope Z_scope.

Definition dc_res (bit : Z -> bool) (s : deflate_state) (n : Z) : option deflate_state * Z :=
  if bit n then (None, Z_MEM_ERROR)
  else if anyd bit n then (None, Z_MEM_ERROR)
  else (Some (ZdDeqCopyU.dcpy s (Z.to_N n) (Z.to_N (tk1 n)) (Z.to_N (tk2 n)) (Z.to_N (tk3 n)) (Z.to_N (tk4 n))), Z_OK).

Lemma dcopy_run : forall (garb : Z -> Z -> Z) s n sch cfg, deflateStateCheck s = false ->
  DeflateApi2.deflateCopy_m (hooksD req_fa garb) s (mkG n sch cfg [])
  = Prog.MRet (dc_res (aef_bit sch (sched_ext cfg)) s n,
               mkG (if aef_bit sch (sched_ext cfg) n then tk1 n else tk5 n) sch cfg
                 (rev (di_log (aef_bit sch (sched_ext cfg)) n (wrap32 (ds_w_size s)) (wrap32 (ds_hash_size s))
                         (wrap32 (ds_lit_bufsize s))))).
Proof.
  intros garb s n sch cfg CHK.
  unfold DeflateApi2.deflateCopy_m. rewrite CHK.
  unfold dc_res, di_log, anyd, ob, ZdDeqCopyU.dcpy.
  unfold tk5, tk4, tk3, tk2, tk1.
  repeat (cbn [sbind sret zalloc zfree try_free hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd option_map];
          lazymatch goal with |- context [aef_bit sch (sched_ext cfg) ?t] => destruct (aef_bit sch (sched_ext cfg) t) end).
  all: cbn [sbind sret zalloc zfree try_free hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd option_map];
       cbv beta iota delta [orb]; reflexivity.
Qed.

 
Definition dc_res14 (garb : Z -> Z -> Z) (bit : Z -> bool) (s : deflate_state) (n : Z) : option deflate_state * Z :=
  if bit n then (None, Z_MEM_ERROR)
  else if anyd bit n then (None, Z_MEM_ERROR)
  else (Some (DeflPend.dcpy14 s (Z.to_N n) (Z.to_N (tk1 n)) (Z.to_N (tk2 n)) (Z.to_N (tk3 n)) (Z.to_N (tk4 n))
                (garb (tk1 n)) (garb (tk2 n)) (garb (tk4 n))), Z_OK).

Lemma dcopy14_run : forall (garb : Z -> Z -> Z) s n sch cfg, deflateStateCheck s = false ->
  Api14.deflateCopy14_m (hooksD req_fa garb) s (mkG n sch cfg [])
  = Prog.MRet (dc_res14 garb (aef_bit sch (sched_ext cfg)) s n,
               mkG (if aef_bit sch (sched_ext cfg) n then tk1 n else tk5 n) sch cfg
                 (rev (di_log (aef_bit sch (sched_ext cfg)) n (wrap32 (ds_w_size s)) (wrap32 (ds_hash_size s))
                         (wrap32 (ds_lit_bufsize s))))).
Proof.
  intros garb s n sch cfg CHK.
  unfold Api14.deflateCopy14_m. rewrite CHK.
  unfold dc_res14, di_log, anyd, ob, DeflPend.dcpy14.
  unfold tk5, tk4, tk3, tk2, tk1.
  repeat (cbn [sbind sret zalloc zfree try_free hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd option_map];
          lazymatch goal with |- context [aef_bit sch (sched_ext cfg) ?t] => destruct (aef_bit sch (sched_ext cfg) t) end).
  all: cbn [sbind sret zalloc zfree try_free hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd option_map];
       cbv beta iota delta [orb]; reflexivity.
Qed.

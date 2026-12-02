(* unit-d (Part D, deflateCopy P,           ): the P twin of                      (first cut by        's              the image's
   modules and names). NEW. The U text's comment follows.
   zlib 1.4 (                  ): remade from             's 1.4 ZdCopyModelU (        , its D4) by the same renames
   (               ); dc_res14 / dcopy14_run are image free and come over word for word. *)
(* (U) unit-d (Part D, deflateCopy U,           ): deflateCopy LAYER C, part 1: the model's run. On a state that passes
   deflateStateCheck, DeflateApi2.deflateCopy_m under [hooksD req_fa garb] from a fresh ghost at tick n is a function of
   the five schedule bits (state, window, prev, head, pending_buf), in ZdInitModelP's terms: its log is deflateInit2_'s
   ([ZdInitModelP.di_log] at the source's w_size / hash_size / lit_bufsize), and its result is the copy [dcpy] when all
   five are granted, Z_MEM_ERROR otherwise.
   zlib 1.4 (                       , the deflateCopy re-walk on U): [dc_res14] / [dcopy14_run] are the same run for
   Api14.deflateCopy14_m, the row the 1.4 binary computes; its log is still [di_log] (1.4 frees pending_buf, head,
   prev, window, then the state: deflateEnd's order) and its result the lead's image-free copy state
   [DeflPend.dcpy14] with the three grants' oracles (window, prev, pending_buf). s3's DUA/Zd/A_dcRun14A is the ASan
   form of the same lemma, word for word over A_dcBlit2A.dcpy14A. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import ZdInitHookP ZdInitModelP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdDeqCopyU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Api14 DeflPend.   (* zlib 1.4: qualified only *)
Import ListNotations.
Open Scope Z_scope.

Definition dc_res (bit : Z -> bool) (s : deflate_state) (n : Z) : option deflate_state * Z :=
  if bit n then (None, Z_MEM_ERROR)
  else if anyd bit n then (None, Z_MEM_ERROR)
  else (Some (ZdDeqCopyU.dcpy s (Z.to_N n) (Z.to_N (tk1 n)) (Z.to_N (tk2 n)) (Z.to_N (tk3 n)) (Z.to_N (tk4 n))), Z_OK).

Lemma dcopy_run : forall (garb : Z -> Z -> Z) s n sch cfg, deflateStateCheck s = false ->
  DeflateApi2.deflateCopy_m (hooksD req_fa garb) s (mkG n sch cfg [])
  = Prog.MRet (dc_res (allocinj_bit sch (sched_ext cfg)) s n,
               mkG (if allocinj_bit sch (sched_ext cfg) n then tk1 n else tk5 n) sch cfg
                 (rev (di_log (allocinj_bit sch (sched_ext cfg)) n (wrap32 (ds_w_size s)) (wrap32 (ds_hash_size s))
                         (wrap32 (ds_lit_bufsize s))))).
Proof.
  intros garb s n sch cfg CHK.
  unfold DeflateApi2.deflateCopy_m. rewrite CHK.
  unfold dc_res, di_log, anyd, ob, ZdDeqCopyU.dcpy.
  unfold tk5, tk4, tk3, tk2, tk1.
  repeat (cbn [sbind sret zalloc zfree try_free hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd option_map];
          lazymatch goal with |- context [allocinj_bit sch (sched_ext cfg) ?t] => destruct (allocinj_bit sch (sched_ext cfg) t) end).
  all: cbn [sbind sret zalloc zfree try_free hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd option_map];
       cbv beta iota delta [orb]; reflexivity.
Qed.

(** zlib 1.4: Api14.deflateCopy14_m's run, the U twin of s3's                               over DeflPend.dcpy14 *)
Definition dc_res14 (garb : Z -> Z -> Z) (bit : Z -> bool) (s : deflate_state) (n : Z) : option deflate_state * Z :=
  if bit n then (None, Z_MEM_ERROR)
  else if anyd bit n then (None, Z_MEM_ERROR)
  else (Some (DeflPend.dcpy14 s (Z.to_N n) (Z.to_N (tk1 n)) (Z.to_N (tk2 n)) (Z.to_N (tk3 n)) (Z.to_N (tk4 n))
                (garb (tk1 n)) (garb (tk2 n)) (garb (tk4 n))), Z_OK).

Lemma dcopy14_run : forall (garb : Z -> Z -> Z) s n sch cfg, deflateStateCheck s = false ->
  Api14.deflateCopy14_m (hooksD req_fa garb) s (mkG n sch cfg [])
  = Prog.MRet (dc_res14 garb (allocinj_bit sch (sched_ext cfg)) s n,
               mkG (if allocinj_bit sch (sched_ext cfg) n then tk1 n else tk5 n) sch cfg
                 (rev (di_log (allocinj_bit sch (sched_ext cfg)) n (wrap32 (ds_w_size s)) (wrap32 (ds_hash_size s))
                         (wrap32 (ds_lit_bufsize s))))).
Proof.
  intros garb s n sch cfg CHK.
  unfold Api14.deflateCopy14_m. rewrite CHK.
  unfold dc_res14, di_log, anyd, ob, DeflPend.dcpy14.
  unfold tk5, tk4, tk3, tk2, tk1.
  repeat (cbn [sbind sret zalloc zfree try_free hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd option_map];
          lazymatch goal with |- context [allocinj_bit sch (sched_ext cfg) ?t] => destruct (allocinj_bit sch (sched_ext cfg) t) end).
  all: cbn [sbind sret zalloc zfree try_free hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd option_map];
       cbv beta iota delta [orb]; reflexivity.
Qed.

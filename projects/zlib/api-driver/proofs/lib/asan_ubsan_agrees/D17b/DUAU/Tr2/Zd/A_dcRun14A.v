(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 2 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*        (zlib 1.4,           ; NEW): deflateCopy LAYER C, the model's run at 1.4, the twin of unit-d's
   DU/Zd/ZdCopyModelU.dcopy_run (which is on 1.3.1's DeflateApi2.deflateCopy_m). On a state that passes
   deflateStateCheck, Api14.deflateCopy14_m under [hooksD req_fa garb] from a fresh ghost at tick n is a function of
   the five schedule bits (state, window, prev, head, pending_buf), in ZdInitModelU's terms: its log is
   deflateInit2_'s ([ZdInitModelU.di_log] at the source's w_size / hash_size / lit_bufsize: 1.4 frees pending_buf,
   head, prev, window, then the state, the order deflateEnd had), and its result is the copy
   [A_dcBlit2A.dcpy14A] with the three grants' oracles (window, prev, pending_buf) when all five are granted,
   Z_MEM_ERROR otherwise. Model only: no walk, no memory. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate Api14.
Import -(notations) ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdInitHookU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdInitModelU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcBlit2A.
Import ListNotations.
Open Scope Z_scope.

Definition dc_res14 (garb : Z -> Z -> Z) (bit : Z -> bool) (s : deflate_state) (n : Z) : option deflate_state * Z :=
  if bit n then (None, Z_MEM_ERROR)
  else if anyd bit n then (None, Z_MEM_ERROR)
  else (Some (A_dcBlit2A.dcpy14A s (Z.to_N n) (Z.to_N (tk1 n)) (Z.to_N (tk2 n)) (Z.to_N (tk3 n)) (Z.to_N (tk4 n))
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
  unfold dc_res14, di_log, anyd, ob, A_dcBlit2A.dcpy14A.
  unfold tk5, tk4, tk3, tk2, tk1.
  repeat (cbn [sbind sret zalloc zfree try_free hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd option_map];
          lazymatch goal with |- context [aef_bit sch (sched_ext cfg) ?t] => destruct (aef_bit sch (sched_ext cfg) t) end).
  all: cbn [sbind sret zalloc zfree try_free hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd option_map];
       cbv beta iota delta [orb]; reflexivity.
Qed.

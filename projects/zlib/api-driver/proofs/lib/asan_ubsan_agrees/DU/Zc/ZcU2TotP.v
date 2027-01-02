(** * DU/Zc/ZcU2TotP: TOT_INFLATE (mmap-port's ZcU2LoopU text,       ) closed by the model proof spec/zmodel/InflateTot
    (unit-d). [tot_inflate]'s type is TOT_INFLATE's body verbatim, so [exact ZcU2TotP.tot_inflate] closes TOT_INFLATE.
    InflateTot loads InfcCall, whose zify flag changes lia in any file that loads this one: load it only where no lia
    follows, or take TOT_INFLATE as a hypothesis and instantiate it with [tot_inflate] at the end. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState GzHeader InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef InflateTot.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2StuckU.
Local Open Scope Z_scope.

Theorem tot_inflate :
  forall (St : Type) (hooks : zhooks St) (s : inflate_state) (zc : ZCall) (flush : Z) (hd : gz_header) (st : St)
         (x : (inflate_state * ZRet) * gz_header) (st' : St),
    ZcU2StuckU.u2_zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
    InflateHead.inflate_hm ivar_16 hooks s zc flush hd st = Prog.MRet (x, st') ->
    InflateCarDef.CAR s ->
    zs_total_out (zr_strm (snd (fst x))) = wrap64 (zs_total_out (zc_strm zc) + zlength (zr_output (snd (fst x)))).
Proof. intros St hooks s zc flush hd st x st' ZC N4 H C. exact (InflateTot.inflate_hm_tot ivar_16 St hooks s zc flush hd st x st' ZC N4 H C). Qed.

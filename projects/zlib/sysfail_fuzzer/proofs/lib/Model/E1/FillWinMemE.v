(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel MemFill DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import FillWinMem.
Local Open Scope Z_scope.

 
 
 

 
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
 
 

Section Pre.
Variable segs : list Segment.
Variables SL SD SB : Z.

 
Definition fw_regionsE (FR S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : list (Z * Z) :=
  [(sp - FR, FR); (S, dsl_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds);
   (p_head p, 2 * ds_hash_size ds); (p_strm p, zsl_SIZE)].

Record fw_preE (FR : Z) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop := FWPREE {
  fp_zstE  : zst segs SL SD SB mem S p zp ds;
  fp_wfE   : fw_wf (ds_w_size ds) (ds_hash_size ds) ds;
  fp_lookE : ds_lookahead ds < MIN_LOOKAHEAD;
  fp_mapE  : mapped mem (sp - FR) FR;
  fp_mapSE : mapped mem S dsl_SIZE;
  fp_mapWE : mapped mem (p_window p) (2 * ds_w_size ds);
  fp_mapPE : mapped mem (p_prev p) (2 * ds_w_size ds);
  fp_mapHE : mapped mem (p_head p) (2 * ds_hash_size ds);
  fp_mapZE : mapped mem (p_strm p) zsl_SIZE;
  fp_spE   : FR <= sp <= 2 ^ 63;
  fp_SE    : 0 <= S /\ S + dsl_SIZE <= 2 ^ 63;
  fp_WE    : 0 < p_window p /\ p_window p + 2 * ds_w_size ds <= 2 ^ 63;
  fp_PVE   : 0 <= p_prev p /\ p_prev p + 2 * ds_w_size ds <= 2 ^ 63;
  fp_HDE   : 0 <= p_head p /\ p_head p + 2 * ds_hash_size ds <= 2 ^ 63;
  fp_strmE : 0 <= p_strm p /\ p_strm p + zsl_SIZE <= 2 ^ 63;
  fp_in64E : 0 <= zp_in zp < 2 ^ 64;
  fp_ilenE : arr_len (cs_input (ds_strm ds)) = 0;
  fp_apartE : apart_all (fw_regionsE FR S sp p zp ds)
}.
End Pre.

End FXG.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
End FXG.
Ltac open_fwpreE HFW :=
  pose proof (fp_spE _ _ _ _ _ _ _ _ _ _ _ HFW) as Lsp;
  pose proof (fp_SE _ _ _ _ _ _ _ _ _ _ _ HFW) as LS;
  pose proof (fp_WE _ _ _ _ _ _ _ _ _ _ _ HFW) as LW;
  pose proof (fp_PVE _ _ _ _ _ _ _ _ _ _ _ HFW) as LPV;
  pose proof (fp_HDE _ _ _ _ _ _ _ _ _ _ _ HFW) as LHD;
  pose proof (fp_strmE _ _ _ _ _ _ _ _ _ _ _ HFW) as Lstrm;
  pose proof (fp_in64E _ _ _ _ _ _ _ _ _ _ _ HFW) as LIN;
  pose proof (fp_ilenE _ _ _ _ _ _ _ _ _ _ _ HFW) as LIL;
  pose proof (wf_wsr _ _ _ (fp_wfE _ _ _ _ _ _ _ _ _ _ _ HFW)) as Lws;
  pose proof (wf_hsr _ _ _ (fp_wfE _ _ _ _ _ _ _ _ _ _ _ HFW)) as Lhs;
  pose proof (wf_ni _ _ _ (fp_wfE _ _ _ _ _ _ _ _ _ _ _ HFW)) as Lni0;
  pose proof (wf_ai _ _ _ (fp_wfE _ _ _ _ _ _ _ _ _ _ _ HFW)) as Lai0;
  pose proof (wf_inlen _ _ _ (fp_wfE _ _ _ _ _ _ _ _ _ _ _ HFW)) as Lil0;
  unfold dsl_SIZE, zsl_SIZE in *.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
End FXG.
Ltac apart_ofE HFW i j :=
  let H := fresh "AP" in
  pose proof (apart_get _ i j (0, 0) (fp_apartE _ _ _ _ _ _ _ _ _ _ _ HFW)
                ltac:(lia) ltac:(cbn; lia)) as H;
  cbn [nth fw_regionsE] in H; unfold apart in H; cbn [fst snd] in H; unfold dsl_SIZE, zsl_SIZE in H.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
End FXG.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
End FXG.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
End FXG.

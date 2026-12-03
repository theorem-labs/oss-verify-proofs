(* W5W (                  , the UBSan bridge): W5N/P/Z_infl_defs2.v md5                                 , its
   image-free lemmas only (iout_bytes_nth / iout_bytes_ext / firstn1_skipn_nth), renamed to the U trees. This replaces
   frz-w1's DEV SHIM (the plain register shape ILOOPg / iscr / NBJg / iarm_openg over the U image): every W5W file that
   stated a lemma on the shim is restated on the U shapes (Zg_infl_a_head, Zg_infl_a_check, Zg_infl_a_match), and no
   W5W file names the shim any more (                  over w5u/d1,           ). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Transparent iout_bytes.
Lemma iout_bytes_nth : forall rest0 c put i, 0 <= i < put ->
  nth_error (iout_bytes rest0 c put) (Z.to_nat i) = Some (Z_to_bv 8 (arr_get (ic_outbuf c) i)).
Proof. intros rest0 c put i Hi. unfold iout_bytes. rewrite nth_error_app1 by (rewrite av8_length; lia). apply av8_nth. lia. Qed.

Lemma iout_bytes_ext : forall rest0 c' c put, ic_outbuf c' = ic_outbuf c -> iout_bytes rest0 c' put = iout_bytes rest0 c put.
Proof. intros rest0 c' c put E. unfold iout_bytes. rewrite E. reflexivity. Qed.
#[local] Opaque iout_bytes.

Lemma firstn1_skipn_nth : forall {A} (l : list A) k b, nth_error l k = Some b -> firstn 1 (skipn k l) = [b].
Proof.
  intros A l. induction l as [|x l IH]; intros k b H; destruct k; cbn in *; try discriminate.
  - injection H as ->. reflexivity.
  - apply IH. exact H.
Qed.

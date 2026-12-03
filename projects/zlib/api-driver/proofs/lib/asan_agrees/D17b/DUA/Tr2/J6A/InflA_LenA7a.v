(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    the      tree's InflA_LenA7a.v (md5                                 ) + len_armA_L7K / len__armA_L7K (zlib 1.4); the four existing statements unchanged *)
(* inflate() on ASan, G5 (g-residue,           ): the LEN and LEN_ arm statements with        's normal-mode
   inflate_fast contract discharged (J6AF/IffspecF.inflate_fast_spec6aF_ok,        ). What they still take: the distance
   half's two statements (InflA_LenXa.lenext_nzA / lenext_ztailA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require IffspecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenXa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenA6a.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Theorem len_armA_LK : lenext_nzA -> lenext_ztailA -> arm_stmtA_L LEN.
Proof. intros LNZ LZT. exact (len_armA_L LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.

Theorem len__armA_LK : lenext_nzA -> lenext_ztailA -> arm_stmtA_L LEN_.
Proof. intros LNZ LZT. exact (len__armA_L LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.

(*                      , zlib 1.4: LEN / LEN_ from ENTRYA_L7 (InflA_LenWa edition 3: no t2), for CODELENS's
   DISTS-built path (inflate +0x2df4 .. +0x2e38 reloads t5, ra, a0, a2, t4, t3, t6, s10 and not t2;        read it
   on the driver's own listing,                                 ,         ..        ) *)
Theorem len_armA_L7K : lenext_nzA -> lenext_ztailA -> arm_stmtA_L7 LEN.
Proof. intros LNZ LZT. exact (len_armA_L7 LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.

Theorem len__armA_L7K : lenext_nzA -> lenext_ztailA -> arm_stmtA_L7 LEN_.
Proof. intros LNZ LZT. exact (len__armA_L7 LNZ LZT IffspecF.inflate_fast_spec6aF_ok). Qed.

Theorem len_armAK : lenext_nzA -> lenext_ztailA -> arm_stmtA LEN.
Proof. intros LNZ LZT. exact (arm_stmtA_of_L LEN (len_armA_LK LNZ LZT)). Qed.

Theorem len__armAK : lenext_nzA -> lenext_ztailA -> arm_stmtA LEN_.
Proof. intros LNZ LZT. exact (arm_stmtA_of_L LEN_ (len__armA_LK LNZ LZT)). Qed.
End FXG.

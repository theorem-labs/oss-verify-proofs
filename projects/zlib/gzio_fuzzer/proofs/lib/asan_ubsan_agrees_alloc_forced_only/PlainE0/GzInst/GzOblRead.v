(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd Layout Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzGhost GzEnv GzMem GzBridgesF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzObl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require GzReadCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzI Require IBridge ILight.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require GzErrno14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require PAvail PLook PDecomp PFetch PRead PApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzR Require PGetc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzRU Require PUngetc PGets.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzOblRead () := KReplay.lz_vm "##gyC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only7PlainE03GzI6ILight=iinit2_spec_LI9!t;m6GzInst4GzSt3GSt00C!t+z4gptr!vFw!t3&9GzModelsL3GDS!vBv5GzEnv3gcl!vCq3GzD9DrvGzDefs5ggops!vF~!vF/IS!t7~!t7,;gm_strerro!xp~!xp-:gm_d_!|B$!t>~!t>,<!t>$deflate!uX~!uX3reset!x1~!x11d_param!z[~!z[-8!t?$end!vm~!vm1i!yG~!yG7i_in!yG~!yG6i!yG~!yG38!t>$end!#9Fz5gaddrC!#86z4genv!t+|6gfram!xh~!xh-5gm_xsK!#:PpH<GzStackTable:gz_xcallee02!#ABz7IBridge>!#AC-ok!vb~!vb1cs!x}yMem=g_m!sH%specI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and!sA:2eq!s@49Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3lebK!scA1!sc<2le!sB<6leb_le!vqo7M!s9$P=R!s/%_iface=RMALLOC_STACK!{mo2Gz;GzContracts9gz_!{j&;K!wP;1!#3Y{9g_mem_i!#4d}5g_stk!t,|;g_stack_sep!#6x}_perm!u;~_own_write!u;~_push!xW~_po!wJ}=g_frame_trans!t5|<!t5'mono!uC~!uC&above!uC~_heap_below!t4|:!t4&img!t2|8g_lo!t0~!u<$sp_bou!#ETw!t2%7g_relr!ynp4Spec5Monad1M!#=I;3sum!#W$sI9IInstance;g!#Lx%_of!t4o2Gz5GzOps7g!#@{$K!#@X;1K!#A9>2!sD=8positive!sKI3!#A-<add!w%rR;GzReadCalls;!#FC,!t6pLib5Image5pseg!#TZ~!#TZ+6gm_zri!#Pf~!#Pf1tin!t<~!t<,9!t<%out!#TS~!#TS0blocks".
Open Scope Z_scope.

Section Img.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The read proofs' [law_img]: the stack's low bound above the image, the stack pointer below 2^63. *)
Lemma gm_law_img : forall c s m O sp tp lo, genv c s m O sp tp lo -> 0x60000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Proof.
  intros c s m O sp tp lo E. split; [exact (g_lo_img c s m O sp tp lo E)|].
  pose proof (g_sp_bound c s m O sp tp lo E). lia.
Qed.

(** zlib 1.4: errno's cell (tp - 164) at [genv]: it exists, lies apart from the free stack and from every owned
    block (tp is the image's RATP, below GLOBALS_TOP <= lo; owned blocks lie below 0x10000 or above 0x60000). *)
Lemma g_errno_cell : GzErrno14.errno_cell_law gaddr genv.
Proof.
  intros c s m O sp tp lo E.
  pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & (errv & ERRC) & TP & _).
  assert (TPr : bv_unsigned tp = RATP) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  split; [exists errv; exact ERRC|].
  split; [rewrite TPr; unfold RATP; lia|].
  split; [rewrite TPr; unfold RATP, GLOBALS_TOP in *; lia|].
  apply Forall_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
  destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
  rewrite TPr. unfold RATP in *. lia.
Qed.

(** zlib 1.4: writes in the free stack, the owned blocks and errno's cell keep [genv] and frame the caller with
    nothing ([genv_munch_e], and [genv_sys]'s frame argument with the owned blocks added). *)
Lemma g_errno_write : GzErrno14.errno_write_law gaddr genv gframe.
Proof.
  intros c s m m' O sp sp' tp lo E Hsp MU WM MI' ERR'.
  pose proof E as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & _ & TP & MI & _).
  assert (TPr : bv_unsigned tp = RATP) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  split.
  - eapply genv_munch_e with (s' := s);
      [exact E| exact MU| exact WM| exact MI'| | | | lia| lia| exact ERR'| reflexivity| apply ghost_keep_eq; reflexivity].
    + constructor; [left; cbn [fst]; exact LOC|]. constructor.
      * right; left. cbn [fst snd]. rewrite TPr.
        unfold RATP, RERRNO, RMallocRep.RLIBC, RCTX, RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
      * apply Forall_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). right; right.
        exists b. split; [apply in_or_app; left; exact Hb| cbn [fst snd]; lia].
    + intros a Ha. cbn [outside]. split; [| split].
      * unfold RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
      * rewrite TPr. unfold RATP, RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
      * apply outside_of_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
        destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
        unfold RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
    + destruct (stk_split psegs m lo (bv_unsigned sp') (bv_unsigned sp) ST ltac:(lia)) as [ST1 _].
      exact (stk_wmono_g _ _ _ _ ST1 WM).
  - split; [| split; [reflexivity| split; [reflexivity| apply ghost_keep_eq; reflexivity]]].
    intros a Ha Hk' _. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia.
    pose proof (gkept_own c s m O sp tp lo a E Ha Hk') as (O1 & O2).
    cbn [outside]. split; [exact O1|]. split; [| exact O2].
    rewrite TPr. intros [H1 H2]. destruct Hk' as [Hk'|[(b & Hb & Hab)|Hs]].
    + unfold RATP, GLOBALS_TOP in *. lia.
    + destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & K2).
      unfold RATP, GLOBALS_TOP in *. lia.
    + unfold gstatic, RERRNO, RATP in *. lia.
Qed.

(** law_heap_top at [genv] (IRealS's inflateInit2 takes it). *)
Lemma gm_heap_top : forall c s m O (sp tp : word) lo,
  genv c s m O sp tp lo -> Forall (fun iv => snd iv <= 2 ^ 47) (fp_of gaddr O).
Proof.
  intros c s m O sp tp lo (HP & _). apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [snd].
  destruct (RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & _ & H4 & _).
  pose proof alloc_ceiling_lt_2p47. lia.
Qed.

End Img.

(** [gm_hyp], plus the single env laws the read proofs and IBridge take one by one, and their callees. *)
Ltac gm_rhyp :=
  first [ gm_hyp
        | exact gm_law_img | exact g_heap_below | exact g_client_laws | exact g_client_sp | exact g_rd_frame
        | exact g_stk | exact g_stack_sep | exact g_perm | exact g_own_write | exact g_push | exact g_pop
        | exact g_frame_trans | exact g_frame_mono | exact g_frame_above | exact g_heap_img | exact g_lo_img
        | exact g_sp_bound | exact g_relro
        | solve [eapply g_free_null_spec; gm_num] | solve [eapply g_fresh_spec] | solve [eapply br_read_eof; gm_num]
        | solve [split; gm_num] ].

Section Read.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation gops := (ggops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
                                gm_i_init2 gm_i_inflate gm_i_reset gm_i_end).
Local Notation stack_of := (gzio_stack_of gm_cs gm_xs).

Hypothesis ERR : gz_error_stmt psegs gops gzio_pc stack_of gaddr genv gframe.

(** zlib 1.4's read chain: the errno laws, gz_decomp (no inflate contract on the read-at-EOF path), and gz_look's
    IRealS inflateInit2 (S form) / inflateReset at [genv]. *)
Local Ltac gm_r14 :=
  first [ gm_rhyp | exact g_errno_cell | exact g_errno_write | exact g_owned_align | exact gm_heap_top
        | exact ERR ].

Lemma gm_avail : gz_avail_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                   gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PAvail.gz_avail_ok with (read_stack := gm_xs XRead). all: gm_r14. Qed.

Lemma gm_availD : gz_avail_stmtD psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                    gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PAvail.gz_avail_okD with (read_stack := gm_xs XRead). all: gm_r14. Qed.

Lemma gm_decomp : PDecomp.gz_decomp_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout
                    gm_i_tin gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PDecomp.gz_decomp_ok. all: first [gm_r14 | exact gm_availD]. Qed.

(** The light instance's inflateInit2 at [genv]: IBridge's, in the 1.3.1 form ... *)
Lemma gm_iinit2L : GzReadCalls.iinit2_spec psegs gops (gm_xs XInflateInit2_) gaddr gm_zri gm_i_tin gm_i_tout
                     gm_iblocks genv gframe.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_GzOblRead ()) [] "##6^p%1p'2g0000g001]S10g003;S11g004XS12g006AS13g007`p,4CE__Q!s=$9@S14g00:iS15p,9vsnprintfg00<ZS16!sT&O1g00>JS17g00@<S18g00AlS19g00C]S1:!sO/EKS1;!s7/G;S1<!s7/HmS1=g00J]S1>!s?+O>S1?g00LKS1@g00Mi!sA&p,4RN__O2S1Ag00OGS1Bg00PgS1Cg00RRS1D!s~$T<Q10Q11Q12Q13Q!st$UkS1EQ1@Q1AQ1BQ1CQ!sS&WV!t,1!s[$1Q!v#1Q!uz-Q17Q18Q19Q!uf-Q!ua-Q!u\-Q1=Q!uR-Q1Eg00Y=S1FQ1Fg00Y[g00Z6S1Gg00ZPS1Hg00[0S1If1f0O2g00[MS1JO3g00[mS1Kf2f1O2pB1000S1LQ1K!sP%Q1GQ1HQ1I!sG%Q1JO3S1M!sO%Q1MQ1Kf3f2!sa'g00\!t2&f1n20010!s#$12!s-%0i201mpB0120i211n!s1$1S1NQ!u2$Q1LpB1120!s+$1S1Of!sz$iS1P!u\%^YS1Q!w%$`@S1R!tk$JO2S1S!ty+Q!sR$Q1QO!u$'dO3i221HpB2122OAg00`Z!xn3g00b=!s;6c\!s;6eA!s;6fa!s;6hF!s;6if!s;6kEg00llg00nRg0109!sJ511_!s;63C!s;64e!s;66I!s;3Q1Rg017jS1TQ10g019C!zg$FO2!sX$9b!{\%g01;HQ!sK$O1!{l'1Q1?O5O3!sP$<eQ1Kg01=@S1Ug01=^S1VQ!s%4g01>CO1!s$'S1W!s/'X!|N'O2!sp%>hQ1UQ1W!{H$!x>&S1Y!sM/NQ1Of0Q!sb,Q!xw0!sy0!xw%!xr%!s`,Y!s`9Y!s`;O4OLO:g01?Eg01@m!~s-4!~v%!sw,@g01BIg01D5g01Ecg01GR!#32$O?eo").
Qed.

(** ... and in the S form zlib 1.4's gz_look takes (the same statement under one more premise, [S mod 8 = 0]). *)
Lemma gm_iinit2 : GzReadCallsG.iinit2_specS psegs gops (gm_xs XInflateInit2_) gaddr gm_zri gm_i_tin gm_i_tout
                    gm_iblocks genv gframe.
Proof.
  intros O S ni ai ti no ao to p1 p2 jmsg jstate jrest Kx HD HO HS _.
  exact (gm_iinit2L O S ni ai ti no ao to p1 p2 jmsg jstate jrest Kx HD HO HS).
Qed.

(** The light instance's inflateReset at [genv] (the model's reset keeps the handle). *)
Lemma gm_ireset : GzReadCallsG.ireset_spec psegs gops (gm_xs XInflateReset) gaddr gm_zri gm_i_tin gm_i_tout
                    gm_iblocks genv gframe.
Proof. unfold gm_zri. eapply ILight.ireset_spec_L. all: gm_r14. Qed.

Lemma gm_look : gz_look_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                  gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof.
  eapply PLook.gz_look_ok with (cstack_of := gm_cs) (init2_stack := gm_xs XInflateInit2_)
                               (reset_stack := gm_xs XInflateReset).
  all: first [ gm_r14 | exact gm_avail | exact gm_iinit2 | exact gm_ireset ].
Qed.

Lemma gm_fetch : gz_fetch_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                   gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PFetch.gz_fetch_ok. all: first [gm_r14 | exact gm_look | exact gm_decomp]. Qed.

Lemma gm_read : gz_read_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                  gm_i_tout gm_dblocks gm_iblocks genv gframe gclient rd_eof.
Proof. eapply PRead.gz_read_ok. all: first [gm_r14 | exact gm_fetch | exact gm_decomp]. Qed.

Lemma gm_read0 : gz_read0_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                   gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PRead.gz_read0_ok. all: first [gm_r14 | exact gm_fetch | exact gm_decomp]. Qed.

Lemma gm_ob_gzread : gzread_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe gclient rd_eof.
Proof. eapply PApi.gzread_ok. all: first [gm_r14 | exact gm_read]. Qed.

Lemma gm_ob_gzfread : gzfread_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                        gm_i_tout gm_dblocks gm_iblocks genv gframe gclient rd_eof.
Proof. eapply PApi.gzfread_ok. all: first [gm_r14 | exact gm_read]. Qed.

Lemma gm_ob_gzgetc : gzgetc_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PGetc.gzgetc_ok. all: first [gm_r14 | exact gm_read0]. Qed.

Lemma gm_ob_gzgetc_ : gzgetc__stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                        gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PGetc.gzgetc__ok. all: first [gm_r14 | exact gm_read0]. Qed.

Lemma gm_ob_gzdirect : gzdirect_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                         gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PFetch.gzdirect_ok. all: first [gm_r14 | exact gm_look]. Qed.

Lemma gm_ob_gzungetc : gzungetc_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                         gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PUngetc.gzungetc_ok. all: first [gm_r14 | exact gm_look | exact gm_fetch]. Qed.

Lemma gm_ob_gzgets : gzgets_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe gclient rd_eof.
Proof. eapply PGets.gzgets_ok. all: first [gm_r14 | exact gm_fetch]. Qed.

End Read.
